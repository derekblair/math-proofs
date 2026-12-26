"""Exact coupled zero-coset/parity check for (t,m,w)=(2,16,1)."""
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import json
import numpy as np
import runpy
R=runpy.run_path(str(Path(__file__).with_name('rank-four-m20-odd-exclusion.py')))
A,Z,H,L,star=R['A'],R['Z'],R['H'],R['L'],R['star']


@lru_cache(None)
def zero_masks(m):
    P=[x for x in range(16) if not(m>>x&1)]
    w=len(P)
    S=np.ones((1<<max(0,w-1),w),dtype=np.int16)
    S[:,1:]=1-2*((np.arange(len(S))[:,None]>>np.arange(max(0,w-1)))&1)
    b=(S@H[P])%3==0
    b=b[np.count_nonzero(b,axis=1)>=5]
    return tuple(int(z) for z in np.unique(b@(1<<np.arange(16))))


def rows():
    for b in range(2):
        for w,J in L(star,b):
            if w%2!=b:continue
            h=np.array(J)@H
            assert all(x%16==0 for x in h)
            u=h//16
            V=zero_masks(sum(int(v!=0)<<i for i,v in enumerate(u)))
            j=abs(J[star])
            if V:
                yield V,tuple(x*x for x in J)+(w,b,1,int(not b and j==6),int(b and j==5),int(b and j==7))


def cases():
    R0=R['R'];G=[g for g in R0['symmetries']() if g[star]==star]
    sig=np.array([1-2*R0['q'](a) for a in range(16)],dtype=int)
    eps=(sig@H)//4
    eligible=[tuple(a for a in range(16) if sig[a]*eps[x]*H[a,x]==1) for x in range(16)]
    assert all(len(S)==10 for S in eligible)
    roots={sum(1<<a for a in K) for Q in eligible for K in combinations(Q,5)}
    B=list(rows());seen=set();n=0
    lhs=tuple(128 if a==star else 144 if a in A else 56 for a in range(16))+(110,8,15)
    Es=tuple(lhs+tail for tail in ((0,3,1),(2,2,0)))
    for m in sorted(roots):
        if m in seen:continue
        seen.update(sum(1<<g[a] for a in range(16) if m>>a&1) for g in G)
        X={r for V,r in B if any(v&m==m for v in V)}
        assert X
        n+=1
        yield m,X,Es
    assert n==347 and len(seen)==len(roots)==3312 and seen==roots


def verify():
    R['independent_slopes']()
    assert all(abs(J[a])!=11 for a in A for w,J in L(a,1) if w%2)
    d=json.loads(Path(__file__).with_name('rank-four-one-flip-odd-certs.json').read_text())
    bank={m:Y for m,Y in d}
    n=0
    for m,X,Es in cases():
        Y=bank[m]
        assert Y and all(all(0<=i<len(Es[0]) for i,_ in y) for y in Y)
        for y in Y:
            assert all(sum(x[i]*t for i,t in y)>=0 for x in X)
        for E in Es:
            assert any(sum(E[i]*t for i,t in y)<0 for y in Y)
            n+=1
    assert n==694 and len(d)==len(bank)==347
    print('verified',n,'zero-sector separations and 80 independent-phase separations')

if __name__=='__main__':
    verify()
