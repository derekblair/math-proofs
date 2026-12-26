#!/usr/bin/env python3
"""Exact rational signed IV.2 pilot: intensity chords and tilt tangents."""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, exp, isqrt, log
import sys

H = 1 << 40
START = Q(1,64)
ANCHOR = Q(1,16)
A = [Q(1,169),Q(1,144),Q(1,100),Q(1,64),Q(1,49),Q(1,36),Q(1,25),Q(1,16),Q(1,12),
     Q(1,9),Q(1,6),Q(1,4),Q(3,8),Q(1,2),Q(5,8),Q(3,4),Q(7,8)]
T = [None]*len(A)
for i,(a,b) in enumerate(zip(A,A[1:])):
    m = (a+b)/2
    t = Q(isqrt((m.numerator*(1<<24))//m.denominator),1<<12)
    assert t>0
    for j in (i,i+1):
        y = 1/t-1-(A[j]-t*t)/(2*t**3)
        T[j] = y if T[j] is None else min(y,T[j])
T[-1] = min(T[-1],ANCHOR)
assert all(t > 0 for t in T)


def cap_root(n,d,a,up):
    r,k=a.numerator,a.denominator
    X=pow(n,r)*pow(H,k)
    Y=pow(d,r)
    z=min(H,max(0,int(H*exp((log(n)-log(d))*r/k))))
    if up:
        z=min(H,z+2)
        if z**k*Y >= X: return z
        lo,hi=z,H
    else:
        z=max(0,z-2)
        if z**k*Y <= X: return z
        lo,hi=0,z
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**k*Y >= X: hi=mid
        else: lo=mid
    if up:
        assert hi**k*Y >= X
        return hi
    assert lo**k*Y <= X
    return lo

@lru_cache(maxsize=None)
def ratio(n,k,q):
    assert 0<q<n and k<=n
    a=(q/k)**k if k else Q(1)
    b=((n-q)/(n-k))**(n-k) if k<n else Q(1)
    v=a*b
    assert 0<v<=1
    return v
@lru_cache(maxsize=None)
def mode(n,k):
    if k>n:return Q(1)
    return Q(comb(n,k)*k**k*(n-k)**(n-k),n**n)
@lru_cache(maxsize=None)
def rail(n,k,q,a,up):
    v=ratio(n,k,q)
    return cap_root(v.numerator,v.denominator,a,up)

def certify(L,R,x,y,i,cells,depth=0):
    a,cap=A[i],T[i]
    assert 0<x<y<L and y<=Q(R,2)
    mid=(x+y)/2
    L0=L
    L=max(L,-(-(2*x).numerator//(2*x).denominator))
    lows,highs=[],[]
    for k in range(L):
        lower = k<mid
        qnear,qfar=(x,y) if lower else (y,x)
        g=rail(R,k,qnear,a,True)
        g0=rail(L,k,qfar,1-a,False) if k<=L else 0
        term=mode(L,k)*Q(g*(H-g0),H*H)
        (lows if lower else highs).append(term)
    Tail=rail(L,L,y,a,True)*H
    for j in range(1,R-L+1):
        z=isqrt((9*H*H)//(25*j))
        if z*z*25*j<9*H*H: z+=1
        assert z*z*25*j>=9*H*H
        Tail+=z*rail(L+j,L,y,a,True)
    highs.append(Q(Tail,H*H))
    a0,a1=sum(lows,Q(0)),sum(highs,Q(0))
    if max(a0,a1)<=cap:
        cells.append((L,R,i,x,y,a0,a1,depth))
        return
    assert depth<9,(L,R,i,x,y,a0,a1,cap)
    certify(L0,R,x,mid,i,cells,depth+1)
    certify(L0,R,mid,y,i,cells,depth+1)


def cover(L,R):
    total=0
    try:
        for i in range(len(A)):
            cuts=[START]+[Q(k) for k in range(1,(R+1)//2)]+[Q(R,2)]
            cells=[]
            for x,y in zip(cuts,cuts[1:]):
                certify(L,R,x,y,i,cells)
            assert cells[0][3]==START and cells[-1][4]==Q(R,2)
            assert all(cells[j][4]==cells[j+1][3] for j in range(len(cells)-1))
            total+=len(cells)
            ratio.cache_clear()
            rail.cache_clear()
    except AssertionError as e:
        if L==R: raise
        ratio.cache_clear()
        rail.cache_clear()
        mid=(L+R)//2
        return cover(L,mid)+cover(mid+1,R)
    print(L,R,total,flush=True)
    return total

bounds=list(map(int,sys.argv[1:]))
assert len(bounds)>1
total=sum(cover(L,R-1) for L,R in zip(bounds,bounds[1:]))
print(f"full={bounds[0]}..{bounds[-1]-1}; cells={total}; signed_checks={2*total}",flush=True)
