"""Integer certificate replay for the t=0, m=20 nonconstant-parity branch."""
from itertools import combinations,product
from pathlib import Path
from collections import Counter
from functools import lru_cache
import json
import numpy as np
import runpy
R=runpy.run_path(str(Path(__file__).with_name('rank-four-distance148-odd.py')))
A,Z,H=R['A'],R['Z'],np.array(R['R']['H'],dtype=np.int16)
L=R['R']['local']
star=A[0]


@lru_cache(None)
def v_masks(u_support):
    P=[x for x in range(16) if not (u_support>>x&1)]
    w=len(P)
    if not w:return ()
    sign=np.ones((1<<(w-1),w),dtype=np.int16)
    sign[:,1:]=1-2*((np.arange(len(sign))[:,None]>>np.arange(w-1))&1)
    F=abs(sign@H[P,:])
    b=np.isin(F,(1,5,7) if w%2 else (2,4,8,10))
    b=b[np.count_nonzero(b,axis=1)>=12]
    return tuple(int(m) for m in np.unique(b@(1<<np.arange(16))))


def rows():
    out=[]
    for h in (0,1):
        for coeff in product((-1,0,1),repeat=6):
            S=np.zeros(16,dtype=np.int16)
            S[list(Z)]=coeff;S[star]=-h
            u=((S@H+1)%3)-1
            b=np.count_nonzero(u)
            if b%2!=h:continue
            J=u@H
            m=sum(int(v!=0)<<i for i,v in enumerate(u))
            V=v_masks(m)
            if not V:continue
            d=abs(int(J[star]))
            f=tuple(int(x)**2 for x in J)+(int(b),h,1,
                     int(not h and d==6),int(h and d==5),int(h and d==7),int(h and d==11))
            out.append((V,f))
    return out


def cases():
    G=R['symmetries']()
    assert {g[star] for g in G}==set(A)
    G=[g for g in G if g[star]==star]
    seen=set();count=0
    bank=rows()
    base=tuple(128 if a==star else 144 if a in A else 56 for a in range(16))+(110,8,15)
    for K in combinations(range(16),12):
        m=sum(1<<x for x in K)
        if m in seen:continue
        seen.update(sum(1<<g[x] for x in K) for g in G)
        X={r for V,r in bank if any(m&x==m for x in V)}
        count+=1
        yield m,X,tuple(base+v for v in ((0,3,1,0),(0,0,0,1),(2,2,0,0)))
    assert len(seen)==1820 and count==231


def independent_slopes():
    # These are independent of the support filter and also of the position of star.
    ia=(0,0,0,0,0,0,1,0,-9,0,0)
    ib=(-5,-1,0,72,0,-8,-4,0,-342,-160,-34)
    ic=(-11,279,0,90,0,-414,-290,684,0,0,0)
    cert=[ia]*2+[ib]*5+[ic]
    v=(3,4,4,4)
    for a in A:
        X=[]
        for i,(b,par) in enumerate(product(range(2),repeat=2)):
            for w,J in L(a,b):
                if w%2!=par:continue
                j=J[a]
                X.append((sum(J[x]**2 for x in A if x!=a),j*j,J[0]**2,w,
                          j if not b else 0,j if b else 0,j*j if not b else 0,
                          *(int(i==k) for k in range(4))))
        for r,y in enumerate(cert):
            E=(1296,128,56,110,0,4,18*r,*v)
            assert sum(i*j for i,j in zip(E,y))<0
            assert all(sum(i*j for i,j in zip(row,y))>=0 for row in X)


def verify():
    independent_slopes()
    d=json.loads(Path(__file__).with_name('rank-four-m20-odd-certs.json').read_text())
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
    assert n==693 and len(d)==len(bank)==231
    # Local row banks also exclude the otherwise possible +11 magnitude.
    assert all(abs(J[a])!=11 for a in A for w,J in L(a,1) if w%2)
    print('verified',n,'common-sector separations and 80 independent-phase separations')

if __name__=='__main__':
    verify()
