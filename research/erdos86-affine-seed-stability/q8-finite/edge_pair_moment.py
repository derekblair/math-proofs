#!/usr/bin/env python3
"""Exact finite-cube Fourier verification for pair moments; no SDP solver asserted."""
from math import comb
from fractions import Fraction
import random
import numpy as np

def K(n,t,w):
    return sum((-1)**l * comb(w,l)*comb(n-w,t-l)
               for l in range(max(0,t-n+w),min(w,t)+1))

def blocks(n,P,O,w):
    D=sum(P[t]*K(n-1,t,w) for t in range(n))
    if w==n-1: return D,None
    L=2*sum(O[t]*K(n-2,t,w) for t in range(n-1))
    return D,L

def geom(n):
    entries=[(x,d) for x in range(1<<n) for d in range(n) if not (x>>d&1)]
    x=np.array([r[0] for r in entries],dtype=np.uint16)
    d=np.array([r[1] for r in entries],dtype=np.int64)
    u=np.left_shift(np.uint16(1),d).astype(np.uint16)
    diffs=(x[:,None]^x[None,:])&~(u[:,None]|u[None,:])
    t=np.bitwise_count(diffs)
    same=d[:,None]==d[None,:]
    return x,d,t,same

def exact_blocks():
    rng=random.Random(836)
    ncases,cols=0,0
    for n in range(3,9):
        x,d,t,same=geom(n)
        for seed in range(10):
            P=np.array([rng.randint(-12,12) for j in range(n)])
            O=np.array([rng.randint(-12,12) for j in range(n-1)]+[0])
            M=np.where(same,P[t],O[t])
            for w in range(n):
                A=rng.sample(range(n),w)
                X=sum(1<<j for j in A)
                ds=[i for i in range(n) if i not in A]
                char=1-2*np.bitwise_count(x&np.uint16(X)).astype(np.int64)%4
                # (-1)^popcount: reduce to F2 before the integer sign.
                char=1-2*(np.bitwise_count(x&np.uint16(X)).astype(np.int64)&1)
                Z=np.stack([char*(d==z) for z in ds],axis=1)
                D,L=blocks(n,P,O,w)
                H=np.full((len(ds),len(ds)),0 if L is None else L,dtype=np.int64)
                np.fill_diagonal(H,D)
                assert np.array_equal(M@Z,Z@H)
                cols+=len(ds)
            ncases+=1
    print('literal integer Fourier controls:',ncases,'matrices,',cols,'columns')

def actual_psd():
    rng=random.Random(837)
    tests=0
    for n in (4,6,8):
        x,d,t,same=geom(n)
        N=len(x)
        Pden=[np.sum(same&(t==j)).item() for j in range(n)]
        Oden=[np.sum(~same&(t==j)).item() for j in range(n-1)]
        for trial in range(10):
            m=rng.randint(N//4,N*4//5)
            V=np.zeros(N,dtype=bool);V[rng.sample(range(N),m)]=True
            raw=V[:,None]&V[None,:]
            P=[Fraction(np.sum(raw&same&(t==j)).item(),Pden[j]) for j in range(n)]
            O=[Fraction(np.sum(raw&~same&(t==j)).item(),Oden[j]) for j in range(n-1)]
            assert P[0]==Fraction(m,N)
            for w in range(n):
                D,L=blocks(n,P,O,w)
                if L is None: assert D>=0
                else:
                    assert D-L>=0 and D+(n-w-1)*L>=0
                    if w==0:assert D+(n-1)*L==m*P[0]
            tests+=1
    print('exact rational Boolean-input PSD controls:',tests)

if __name__=='__main__':
    exact_blocks()
    actual_psd()
