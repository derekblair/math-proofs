#pragma once
#include "wheel.hpp"
#include <openssl/evp.h>
#include <charconv>
#include <climits>
#include <memory>
#include <sstream>
namespace wheel {
constexpr const char* expected="3f235b27e65b68ace2833dc299254565d66c47f1eed3910cc6c5f46739568da0";

// In dense lexicographic order, an earlier nonzero loses to a later one.
inline bool dense_less(const Row& x, const Row& y) {
    size_t j=0;
    while (j<min(x.size(),y.size()) && x[j]==y[j]) ++j;
    if (j==min(x.size(),y.size())) return x.size()<y.size();
    if (x[j].first!=y[j].first) return x[j].first>y[j].first;
    return x[j].second<y[j].second;
}
inline string digest(const vector<Row>& all) {
    unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(),EVP_MD_CTX_free);
    require(ctx && EVP_DigestInit_ex(ctx.get(),EVP_sha256(),nullptr)==1,"SHA init");
    bool first=true;
    for (auto& x : all) {
        char buf[D*12], *p=buf;
        if (!first) *p++='\n';
        first=false;
        auto it=x.begin();
        for (int i=0; i<D; ++i) {
            if (i) *p++=',';
            if (it==x.end() || it->first!=i) *p++='0';
            else {
                p=to_chars(p,buf+sizeof buf,it->second).ptr;
                ++it;
            }
        }
        require(EVP_DigestUpdate(ctx.get(),buf,p-buf)==1,"SHA update");
    }
    unsigned char bytes[32];
    unsigned n;
    require(EVP_DigestFinal_ex(ctx.get(),bytes,&n)==1 && n==32,"SHA final");
    string hex, digits="0123456789abcdef";
    for (unsigned b : bytes) {hex+=digits[b>>4]; hex+=digits[b&15];}
    return hex;
}
inline string repr(const Row& x) {
    ostringstream out;
    for (auto [i,v] : x) out<<' '<<i<<'='<<v;
    return out.str();
}
inline int64_t direct(const System& s, const Row& x, const Row& y) {
    int64_t z=0;
    for (auto [i,a] : x) for (auto [j,b] : y) z+=int64_t(a)*s.W[i][j]*b;
    return z;
}
inline int64_t ring(const System& s, const Row& x) {
    int64_t z=0;
    for (auto [i,v] : x) z+=int64_t(v)*s.hub[i];
    return z;
}
inline void sweep(const System& s, const vector<Row>& reps, const vector<Row>& all) {
    int64_t mass=0;
    for (auto& x : all) {
        int64_t m=0;
        for (auto [i,v] : x) m+=v;
        mass=max(mass,m);
    }
    int w=0,h=0;
    for (int i=0; i<D; ++i) {
        h=max(h,abs(s.hub[i]));
        for (int v:s.W[i]) w=max(w,abs(v));
    }
    require(__int128(mass)*mass*w<=INT_MAX && mass*h<=INT_MAX,"integer bounds");
    cout<<"mass="<<mass<<" W="<<w<<" H="<<h<<" bound="<<mass*mass*w<<endl;
    int64_t hmin=INT_MAX,hmax=INT_MIN,hzero=0,hneg=0;
    for (auto& x:all) {
        int64_t v=ring(s,x);
        hmin=min(hmin,v); hmax=max(hmax,v); hzero+=(v==0);
        if (v<0 && hneg++==0) cerr<<"FAIL hub "<<v<<repr(x)<<endl;
    }
    cout<<"hub="<<all.size()<<" min="<<hmin<<" max="<<hmax<<" zero="<<hzero
        <<" negative="<<hneg<<endl;
    constexpr int L=16;
    int n=reps.size(), lo=INT_MAX, hi=INT_MIN;
    int64_t checks=0,zero=0,neg=0;
    int badx=-1,bady=-1;
    #pragma omp parallel for reduction(+:checks,zero,neg) reduction(min:lo) reduction(max:hi) schedule(static)
    for (int base=0; base<n; base+=L) {
        // Transpose a block of left images. No table of pair values.
        alignas(64) int images[D][L]{};
        const int len=min(L,n-base);
        for (int t=0; t<len; ++t)
            for (auto [i,v] : reps[base+t])
                for (int j=0; j<D; ++j) images[j][t]+=v*s.W[i][j];
        for (int k=0; k<int(all.size()); ++k) {
            alignas(64) int sums[L]{};
            for (auto [j,b] : all[k]) {
                #pragma omp simd
                for (int t=0; t<L; ++t) sums[t]+=b*images[j][t];
            }
            for (int t=0; t<len; ++t) {
                int v=sums[t];
                lo=min(lo,v); hi=max(hi,v);
                ++checks; zero+=(v==0);
                if (v<0) {
                    ++neg;
                    #pragma omp critical
                    if (badx<0) {badx=base+t; bady=k;}
                }
            }
            if (k==base && sums[0]!=direct(s,reps[base],all[k])) abort();
        }
    }
    if (badx>=0) cerr<<"FAIL pair "<<direct(s,reps[badx],all[bady])<<"\nx"
                     <<repr(reps[badx])<<"\ny"<<repr(all[bady])<<endl;
    cout<<"pairs="<<checks<<" min="<<lo<<" max="<<hi<<" zero="<<zero
        <<" negative="<<neg<<endl;
    require(!neg && !hneg && checks==3187825333LL && all.size()==111881,"sweep");
}
} // namespace wheel
