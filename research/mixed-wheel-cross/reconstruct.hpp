#pragma once
#include "wheel.hpp"

namespace wheel {
// Recover a proposed rational solution on a QR support by elimination mod
// 2^61-1. Even if this does not have unique small lifts, verify() still
// must check the resulting identity over the integers.
namespace lift {
using U=uint64_t;
constexpr U P=(U(1)<<61)-1;
inline U mul(U x,U y) {return (__uint128_t(x)*y)%P;}
inline U inverse(U a) {
    U ans=1;
    for (U e=P-2; e; e>>=1) {
        if (e&1) ans=mul(ans,a);
        a=mul(a,a);
    }
    return ans;
}
inline bool solve(const Row& y, const vector<const Row*>& cols,
                  vector<int64_t>& numerators, int64_t& denominator) {
    int k=cols.size(), n=y.size();
    if (!k || k>n) return false;
    vector<vector<U>> a(n,vector<U>(k+1));
    int pos[D]{};
    for (int i=0; i<n; ++i) {
        pos[y[i].first]=i;
        a[i][k]=y[i].second;
    }
    for (int j=0; j<k; ++j)
        for (auto [ix,v] : *cols[j]) a[pos[ix]][j]=v;
    for (int j=0; j<k; ++j) {
        int h=j;
        while (h<n && !a[h][j]) ++h;
        if (h==n) return false;
        swap(a[h],a[j]);
        U inv=inverse(a[j][j]);
        for (int l=j+1; l<=k; ++l) a[j][l]=mul(a[j][l],inv);
        for (int i=0; i<n; ++i) if (i!=j && a[i][j]) {
            U v=P-a[i][j];
            for (int l=j+1; l<=k; ++l) {
                U z=a[i][l]+mul(a[j][l],v);
                a[i][l]=z>=P ? z-P : z;
            }
        }
    }
    denominator=1;
    for (int j=0; j<k; ++j) {
        U x=P, yj=a[j][k];
        int64_t b=0,d=1;
        while (yj>=(U(1)<<30)) {
            int64_t q=x/yj;
            x-=q*yj;
            swap(x,yj);
            b-=q*d;
            swap(b,d);
        }
        if (d<=0 || denominator/gcd(denominator,d)>(int64_t(1)<<50)/d) return false;
        denominator=denominator/gcd(denominator,d)*d;
    }
    for (int j=0; j<k; ++j) numerators.push_back(mul(denominator,a[j][k]));
    return true;
}
} // namespace lift
} // namespace wheel
