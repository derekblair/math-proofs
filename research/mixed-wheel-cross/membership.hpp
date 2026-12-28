#pragma once
#include "wheel.hpp"
#include "reconstruct.hpp"
#include <cmath>


namespace wheel {
// Nonnegative inputs imply that a column using any coordinate outside
// the target cannot participate. Bucket supports by their rarest coordinate.
using Mask = array<uint64_t,(D+63)/64>;
inline Mask support(const Row& x) {
    Mask m{};
    for (auto [i,v] : x) m[i>>6]|=uint64_t(1)<<(i&63);
    return m;
}
struct Group {
    Mask mask;
    vector<int> ids;
};
struct Index {
    vector<Row> rows;
    array<vector<Group>,D> groups;
    explicit Index(const vector<Row>& reps, const System& s) {
        array<int,D> freq{};
        map<Mask,vector<int>> by_mask;
        for (auto& x : reps) for (auto& y : s.orbit(x)) {
            for (auto [i,v] : y) ++freq[i];
            by_mask[support(y)].push_back(rows.size());
            rows.push_back(move(y));
        }
        for (auto& [m,ids] : by_mask) {
            int best=rows[ids[0]][0].first;
            for (auto [i,v] : rows[ids[0]]) if (freq[i]<freq[best]) best=i;
            groups[best].push_back({m,move(ids)});
        }
    }
    vector<int> candidates(const Row& x) const {
        Mask m=support(x);
        vector<int> ids;
        for (auto [i,v] : x) for (auto& g : groups[i]) {
            uint64_t bad=0;
            for (size_t k=0; k<m.size(); ++k) bad |= g.mask[k] & ~m[k];
            if (!bad) ids.insert(ids.end(),g.ids.begin(),g.ids.end());
        }
        return ids;
    }
};

// The only acceptance test. Cross-multiply and compare *every* coordinate.
// At most 465 columns, each entry below 2^31 and each numerator below 2^61.
inline bool verify(const Row& y, const vector<const Row*>& cols,
                   const vector<int64_t>& nums, int64_t den) {
    if (den<=0 || cols.size()!=nums.size() || cols.size()>D) return false;
    __int128 r[D]{};
    for (auto [i,v] : y) r[i]=__int128(v)*den;
    for (size_t j=0; j<cols.size(); ++j) {
        if (nums[j]<0) return false;
        for (auto [i,v] : *cols[j]) r[i]-=__int128(v)*nums[j];
    }
    for (auto t : r) if (t!=0) return false;
    return true;
}

inline int64_t guess_den(double x) {
    int64_t a=0,b=1;
    double t=x;
    for (int i=0; i<36; ++i) {
        double frac=t-floor(t);
        if (abs(x*b-round(x*b))<1e-8 || frac==0) return b;
        t=1/frac;
        if (t>1e8) break;
        int64_t next=a+b*int64_t(t);
        if (next>100000000) break;
        a=b; b=next;
    }
    return 0;
}
inline bool recover(const Row& y, const vector<const Row*>& cols,
                    const vector<double>& weights, int64_t& d) {
    vector<int64_t> z;
    d=1;
    for (double v : weights) {
        if (!(v>=-1e-8 && v<1e12)) return false;
        int64_t b=guess_den(v*d);
        if (!b || d*b>100000000) return false;
        d*=b;
    }
    for (double v : weights) {
        if (v*d>1e18) return false;
        z.push_back(llround(v*d));
    }
    return verify(y,cols,z,d);
}

// Floating point proposes supports and weights. Only verify() can accept.
// Incremental thin QR with a second orthogonalization pass. Restore upper
// triangular form after releasing a column by rotating neighboring Q vectors.
struct Search {
    int n, stride, count;
    int64_t den=0;
    bool modular=false;
    vector<double> a, y, scale, q, r, rhs, coef, trial, residual;
    vector<int> active;
    vector<unsigned char> used;
    double dot(const double* x, const double* z) const {
        double ans=0;
        #pragma omp simd reduction(+:ans)
        for (int i=0; i<stride; ++i) ans+=x[i]*z[i];
        return ans;
    }
    double* A(int j) { return a.data()+j*stride; }
    double* Q(int j) { return q.data()+j*stride; }
    double& R(int i,int j) { return r[i*n+j]; }
    bool append(int col) {
        int k=active.size();
        copy_n(A(col),stride,Q(k));
        for (int pass=0; pass<2; ++pass) for (int j=0; j<k; ++j) {
            double alpha=dot(Q(j),Q(k));
            if (!pass) R(j,k)=alpha; else R(j,k)+=alpha;
            for (int i=0; i<stride; ++i) Q(k)[i]-=alpha*Q(j)[i];
        }
        R(k,k)=sqrt(dot(Q(k),Q(k)));
        if (R(k,k)<1e-12) return false;
        for (int i=0; i<stride; ++i) Q(k)[i]/=R(k,k);
        rhs[k]=dot(y.data(),Q(k));
        active.push_back(col);
        coef[k]=0;
        return true;
    }
    static void rotate(double& x, double& y, double c, double s) {
        double a=c*x+s*y;
        y=c*y-s*x;
        x=a;
    }
    void release(int h) {
        int k=active.size();
        used[active[h]]=0;
        active.erase(active.begin()+h);
        for (int j=h; j<k-1; ++j) {
            coef[j]=coef[j+1];
            for (int i=0; i<=j+1; ++i) R(i,j)=R(i,j+1);
        }
        for (int j=h; j<k-1; ++j) {
            double x=R(j,j), b=R(j+1,j), d=sqrt(x*x+b*b);
            double c=x/d, s=b/d;
            for (int l=j; l<k-1; ++l) rotate(R(j,l),R(j+1,l),c,s);
            rotate(rhs[j],rhs[j+1],c,s);
            for (int i=0; i<stride; ++i) rotate(Q(j)[i],Q(j+1)[i],c,s);
        }
    }
    bool solve() {
        residual=y;
        double yn=sqrt(dot(y.data(),y.data()));
        for (int step=0; step<6*n+10; ++step) {
            int k=active.size();
            double err=sqrt(dot(residual.data(),residual.data()));
            if (err<yn*1e-11) return true;
            if (k>=n) return false;
            double best=err*1e-11;
            int col=-1;
            for (int j=0; j<count; ++j) if (!used[j]) {
                double z=dot(A(j),residual.data());
                if (z>best) { best=z; col=j; }
            }
            if (col<0) return false;
            used[col]=1;
            if (!append(col)) continue;
            for (;;) {
                k=active.size();
                double alpha=1;
                int h=-1;
                for (int i=k-1; i>=0; --i) {
                    double u=rhs[i];
                    for (int j=i+1; j<k; ++j) u-=R(i,j)*trial[j];
                    trial[i]=u/R(i,i);
                    if (trial[i]<=0) {
                        double f=coef[i]>0 ? coef[i]/(coef[i]-trial[i]) : 0;
                        if (f<=alpha) { alpha=f; h=i; }
                    }
                }
                if (h<0) { copy_n(trial.data(),k,coef.data()); break; }
                for (int i=0; i<k; ++i) coef[i]+=alpha*(trial[i]-coef[i]);
                release(h);
            }
            residual=y;
            for (int j=0; j<int(active.size()); ++j)
                for (int i=0; i<stride; ++i) residual[i]-=rhs[j]*Q(j)[i];
        }
        return false;
    }
    bool inside(const Row& target, const Index& B, const vector<int>& ids, int variant=0) {
        n=target.size();
        stride=(n+3)&~3;
        count=ids.size();
        if (!count) return false;
        int pos[D]{};
        y.assign(stride,0);
        vector<double> factor(n,1);
        for (int i=0; i<n; ++i) {
            auto [ix,v]=target[i];
            pos[ix]=i;
            if (variant==1) factor[i]=1./v;
            if (variant==2) factor[i]=1./sqrt(v);
            y[i]=v*factor[i];
        }
        scale.resize(count);
        a.assign(size_t(stride)*count,0);
        for (int j=0; j<count; ++j) {
            for (auto [ix,v] : B.rows[ids[j]]) A(j)[pos[ix]]=v*factor[pos[ix]];
            scale[j]=1/sqrt(dot(A(j),A(j)));
            for (int i=0; i<n; ++i) A(j)[i]*=scale[j];
        }
        active.clear(); used.assign(count,0);
        q.resize(n*stride); r.resize(n*n);
        rhs.resize(n); coef.resize(n); trial.resize(n);
        if (!solve()) return false;
        vector<const Row*> cols;
        vector<double> weights;
        for (int j=0; j<int(active.size()); ++j) {
            int i=active[j];
            cols.push_back(&B.rows[ids[i]]);
            weights.push_back(coef[j]*scale[i]);
        }
        modular=false;
        if (recover(target,cols,weights,den)) return true;
        modular=true;
        vector<int64_t> z;
        return lift::solve(target,cols,z,den) && verify(target,cols,z,den);
    }
};
} // namespace wheel
