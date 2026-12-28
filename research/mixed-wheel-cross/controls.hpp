#pragma once
#include "membership.hpp"
#include "results.hpp"

namespace wheel {
// Alternative scoring without gluing diagrams. On three vertices, distance
// at most two is equivalent to connectivity. Each mask includes the vertex.
inline bool connected(const Blocks& a, const Blocks& b, int i, int j) {
    return ((a[i]|b[i]) & (a[j]|b[j])) != 0;
}
inline int value(bool u, bool o, bool odd) {
    if (odd) return int(o)-2;
    return int(o)*(2-int(u));
}
inline int rim_reference(const Diagram& a,const Diagram& b) {
    int odd=a.odd^b.odd;
    if (odd&1) return 0;
    for (int i=0; i<3; ++i) for (int j=0; j<3; ++j)
        if ((a.mark[i]|b.mark[i]|a.mark[j]|b.mark[j])==3 &&
            connected(a.u,b.u,i,j)) return 0;
    int f=value(connected(a.u,b.u,1,2),connected(a.o,b.o,1,2),odd&2);
    if ((a.u[0]|b.u[0])==1) f*=2;
    if ((a.o[0]|b.o[0])==1) f*=2;
    return f;
}
inline void controls(const System& s) {
    for (int i=0; i<D; ++i) {
        const Diagram& a=s.basis[i];
        // Identifying s with t chooses exactly one parity of the U-link.
        int ring_score=(a.mark[1]|a.mark[2])==3 ? 0 :
                       value(a.u[0]!=1,a.o[0]!=1,a.odd&1);
        require(ring_score==s.hub[i],"direct hub table");
        for (int j=0; j<D; ++j) if (rim_reference(a,s.basis[j])!=s.W[i][j])
            throw runtime_error("direct rim table");
    }
    Row n=s.seed(link("N")), x=s.seed(link("X"));
    require(direct(s,n,n)==0 && direct(s,x,x)==8,"plain and X controls");
    // Lower the separated-U, joined-O entry of f0 by one on the N,N pair.
    // Only the O,O term changes. Forgetting the isolated hub costs 2*2.
    int lowered=0;
    for (auto [i,a]:n) for (auto [j,b]:n) {
        int loss=(i==x[0].first && j==x[0].first) ? 4 : 0;
        lowered+=a*b*(s.W[i][j]-loss);
    }
    require(lowered==-4,"negative pair control");
    require(verify(n,{&n},{2},2),"valid combination");
    require(!verify(n,{&n},{1},2) && !verify(n,{&n,&n},{2,-1},1)
            && !verify(n,{&x},{1},1) && !verify(n,{&n},{0},0),"invalid combination");
    cout<<"controls: 216225 pair and 465 hub coefficients agree, "
          "perturbed score=-4, four bad certificates rejected"<<endl;
}
} // namespace wheel
