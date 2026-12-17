#!/usr/bin/env python3
"""Explicit row/domino plus 12-cycle surgery, checked for finite parameters."""
import sys
from verify import check

DOMINOES=((-2,13),(1,12),(-2,7),(1,6))
ENDS=((0,17),(-1,3))
SWITCH=((0,-1,-1),(0,0,-1),(1,0,-1),(1,0,-2),(1,0,-3),(1,0,-4),
        (0,0,-4),(0,-1,-4),(1,-1,-4),(1,-1,-3),(1,-1,-2),(1,-1,-1))


def path_for(a,raw=False):
    assert a>=31 and a%40==31
    b=20;n=a*a+b*b;k=(-a*pow(b,-1,n))%n
    point=lambda i,j:(i+j*k)%n
    rows=set(range(n-a,n))
    for i,j in DOMINOES:
        d={point(i,j),point(i,j+1)}
        assert len(d)==2 and not rows&d
        rows|=d
    p,q=(point(i,j) for i,j in ENDS)
    assert p!=q and p not in rows and q not in rows
    E=[set() for _ in range(2*n)]
    def add(u,v):E[u].add(v);E[v].add(u)
    for side,d in enumerate((1,k)):
        x=n-1;prev=1
        for _ in range(n):
            want=2 if x in rows else 0 if not side and x in (p,q) else 1
            curr=want-prev
            assert curr in (0,1)
            y=(x+d)%n
            if curr:add(side*n+x,side*n+y)
            x=y;prev=curr
        assert prev==1
    for i in range(n):
        if i not in rows:add(i,n+i)

    w=[l*n+point(i,j) for l,i,j in SWITCH]
    assert len(set(w))==len(w)
    for h,(u,v) in enumerate(zip(w,w[1:]+w[:1])):
        assert (v in E[u])==bool(h%2)
        if u//n!=v//n:
            assert u%n==v%n
        else:
            d=1 if u<n else k
            assert (v-u)%n in (d,n-d)
    for u,v in zip(w,w[1:]+w[:1]):
        E[u]^={v};E[v]^={u}
    assert all(len(N)==(1 if i in (p,q) else 2) for i,N in enumerate(E))
    out=[p];before=-1
    while out[-1]!=q:
        u=out[-1];V=E[u]-{before}
        assert len(V)==1 and len(out)<2*n
        v=next(iter(V));out.append(v);before=u
    K=min(k,n-k)
    spokes=n-a-12
    assert check(n,K,out,spokes)==spokes and 3*spokes>=2*n-1
    return (n,k,out) if raw else (n,K,spokes)


if __name__=="__main__":
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 511
    for a in range(31,limit+1,40):
        print("a",a, "rim length, jump, spokes",path_for(a),flush=True)
