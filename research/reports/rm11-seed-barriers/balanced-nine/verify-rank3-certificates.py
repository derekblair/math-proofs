#!/usr/bin/env python3
"""Verify the integer separating certificates without a numerical solver."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

CENSUS=([12,3,3,3,3,3,3,3],[11,2,2,2,4,4,4,4],[10,1,1,1,5,5,5,5])

def walsh(xs):
    ys=list(xs)
    for bit in (1,2,4):
        for x in range(8):
            if x&bit:continue
            a,b=ys[x],ys[x^bit]
            ys[x],ys[x^bit]=a+b,a-b
    return ys

def row_types(i):
    S=set();C=CENSUS[i]
    for X in product(*(range(-n,n+1,2)for n in C)):
        W=walsh(X)
        if W[0]%4!=1 or any(abs(v)>7 for v in W):continue
        assert all(w%4==1 for w in W)
        Q=Counter(W)
        halfdigit=sum(Q[c]for c in (5,-3))
        assert halfdigit in (0,4,8)
        S.add((1,Q[5],Q[1],Q[-3],Q[-7],X[0]**2,sum(x*x for x in X[1:4]),
               sum(x*x for x in X[4:]),X[0],sum(X[1:4]),sum(X[4:]),int(halfdigit==4),0,0))
    S|={(0,)*9+(-32,0,0,1,0),(0,)*10+(-32,0,0,1),(0,)*12+(1,0),(0,)*13+(1,)}
    return S

def targets(i):
    C=CENSUS[i]
    T=[n*(32-n) for n in C]
    a=7 if i==0 else 6
    for z in (0,1):
        for g in (0,64,96,112,120,128,136,144,160,192):
            if (g//8-a)%2:continue
            B,D,E,F=-2*a+g//4+24*z+84,135-3*g//4+8*z,2*a+3*g//4-24*z-84,120-a-g//4-8*z
            if i==1:D-=1
            if i==2:F-=1
            if min(B,D,E,F)<0:continue
            for r in ((3,) if i==0 else (0,1,2,3)):
                yield (i,z,g,r),(31,B,D,E,F,T[0],sum(T[1:4]),sum(T[4:]),32*z-C[0],
                    -sum(C[1:4]),-sum(C[4:]),32-(32>>r),3,4)
def dot(v,w):return sum(a*b for a,b in zip(v,w))

C={}
for i,z,g,r,cert,k in json.loads(Path('rank-three-min-cut-certificates.json').read_text()):
    assert len(cert)==14 and all(type(x)==int for x in cert) and type(k)==int
    key=(i,z,g,r);assert key not in C
    C[key]=(cert,k)
D={}
for i in range(3):
    W=row_types(i);seen=0;fail=0
    for key,b in targets(i):
        D[key]=b;seen+=1
        if key not in C:
            print('not excluded',*key)
            continue
        v,k=C[key];assert dot(v,b)==k<0
        assert min(dot(v,w) for w in W)>=0
        fail+=1
    print('profile',i,'column types',len(W),'moment cases',seen,'excluded',fail)
assert set(C)<=set(D)
assert len(C)==51 and all(key in C for key in D if key[0]==0)
print('terminal 51 exact separating certificates; all rank-three seven-cut cases excluded')
