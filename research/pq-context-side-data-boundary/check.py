#!/usr/bin/env python3
from collections import Counter
from itertools import product, combinations

def separation():
    Q=3; q=range(Q); V=list(product(q,repeat=2)); total=0
    for d in q:
        hist={}; pub=[Counter(),Counter()]
        for A,B,K1,K2 in product(q,q,V,V):
            U=(A,B); W=(B,A)
            y=tuple((r-d*k)%Q for r,k in zip(U+W,K1+K2))
            a,b=hist.setdefault(y,(Counter(),Counter()))
            a[K1]+=1; b[K2]+=1;total+=1
            if d:
                S=(K2[1]+(y[3]-y[0])*pow(d,-1,Q))%Q
                assert S==K1[0]
                for bit in range(2):
                    pub[bit][(y,K2[1],K1[1],(bit+K1[0])%Q)]+=1
        for a,b in hist.values():
            assert set(a)==set(b)==set(V)
            assert len(set(a.values()))==len(set(b.values()))==1
        if d: assert not (set(pub[0])&set(pub[1]))
    # Single-context one-time toy encryption has identical distributions.
    assert Counter((b,a) for a,b in V)==Counter((b,(a+1)%Q) for a,b in V)
    return total

def rank(A,q=5):
    A=[list(r) for r in A]; d=0
    if not A:return 0
    for j in range(len(A[0])):
        k=next((i for i in range(d,len(A)) if A[i][j]%q),None)
        if k is None:continue
        A[k],A[d]=A[d],A[k];z=pow(A[d][j]%q,-1,q)
        A[d]=[v*z%q for v in A[d]]
        for i in range(d+1,len(A)):
            z=A[i][j]; A[i]=[(a-z*b)%q for a,b in zip(A[i],A[d])]
        d+=1
    return d

def striped():
    Q=5; dims=[3,2,2,1]; M=len(dims); f=2; E=3; s=3
    loc=[(i,j) for i,d in enumerate(dims) for j in range(d)]
    W=len(loc); cols=[min(s,sum(d>j for d in dims)) for j in range(max(dims))]
    assert sum(cols)==sum(sorted(dims,reverse=True)[:s])==7
    offsets=[sum(cols[:j]) for j in range(len(cols))]; S=sum(cols)
    n=(f+1)*W+(E-1)*f*S
    def row(j,x,k):
        i,l=loc[k]
        a=[0]*n
        a[k]=pow(x,f,Q)
        for r in range(f):
            a[(r+1)*W+k]=pow(x,r,Q)
        for e in range(j):
            for r in range(f):
                z=(f+1)*W+(e*f+r)*S+offsets[l]
                for t in range(cols[l]):
                    a[z+t]=pow(x,r,Q)*pow(i,t,Q)%Q
        return a
    def unit(i):
        a=[0]*n;a[i]=1;return a
    hit=0
    for Fs in product(list(combinations(range(1,5),2)),repeat=E):
        base=[row(j,x,k) for j,F in enumerate(Fs) for x in F for k in range(W)]
        for o in range(M):
            plus=base+[unit(k) for k,(i,l) in enumerate(loc) if i==o]
            d=rank(plus)
            for T in combinations([i for i in range(M) if i!=o],2):
                tst=[unit(k) for k,(i,l) in enumerate(loc) if i in T]
                assert rank(plus+tst)==d+len(tst)
                hit+=1
    return hit

if __name__=='__main__':
    print('F3 key-only/external artifact joint configurations:',separation())
    print('F5 weighted raw capture/Open/pair-Test exact ranks:',striped())
