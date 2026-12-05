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

def nth_ceil(mn,md,wn,wd,r,d):
    num = pow(mn,d-r)*pow(wn,r)*pow(H,d)
    den = pow(md,d-r)*pow(wd,r)
    # A guess only. The following exact inequalities certify the result.
    u = min(H,max(1,int(H*exp(((d-r)*(log(mn)-log(md))+r*(log(wn)-log(wd)))/d))+2))
    if u**d*den < num:
        lo,hi=u,H
        assert hi**d*den >= num
        while hi-lo>1:
            j=(lo+hi)//2
            if j**d*den >= num: hi=j
            else: lo=j
        u=hi
    assert u**d*den >= num
    return u

@lru_cache(maxsize=None)
def endpoint(n,q,r,d):
    p=q/n
    b,c=p.numerator,p.denominator
    out=[]
    md=n**n
    wd=c**n
    for k in range(n+1):
        ch=comb(n,k)
        mn=ch*k**k*(n-k)**(n-k)
        wn=ch*b**k*(c-b)**(n-k)
        u=nth_ceil(mn,md,wn,wd,r,d)
        out.append((u,u-wn*H//wd))
    return tuple(out)

def certify(n,lo,hi,i,cells,depth=0):
    a,T0=A[i],T[i]
    assert 0<lo<hi<=Q(n,2)
    mid=(lo+hi)/2
    rr=[endpoint(n,q,a.numerator,a.denominator) for q in (lo,hi)]
    vals=[]
    for up in (False,True):
        K=[k for k in range(n+1) if (k>mid if up else k<mid)]
        G={k:max(row[k][0] for row in rr) for k in K}
        U0=Q(sum(G.values()),H)
        U1=Q(sum(k*G[k] for k in K),H)
        C=a*(U1/lo**2+4*U0/n)+2/lo
        vals.append(max(Q(sum(row[k][1] for k in K),H) for row in rr)+C*(hi-lo)**2/8)
    if max(vals)<=T0:
        cells.append((i,n,lo,hi,*vals,depth))
    else:
        assert depth<20,(i,n,lo,hi,T0,vals)
        certify(n,lo,mid,i,cells,depth+1)
        certify(n,mid,hi,i,cells,depth+1)

N=int(sys.argv[1]) if len(sys.argv)>1 else 8
assert 1<=N<=128
counts=[]
maxratio=(Q(0),None)
for i in range(len(A)):
    count=0
    for n in range(1,N+1):
        cuts=[START]+[Q(k) for k in range(1,(n+1)//2)]+[Q(n,2)]
        cells=[]
        for lo,hi in zip(cuts,cuts[1:]):
            assert not any(lo<k<hi for k in range(1,n+1))
            certify(n,lo,hi,i,cells)
        assert cells[0][2]==START and cells[-1][3]==Q(n,2)
        assert all(cells[j][3]==cells[j+1][2] for j in range(len(cells)-1))
        count+=len(cells)
        for c in cells:
            ratio=max(c[4:6])/T[i]
            if ratio>maxratio[0]: maxratio=(ratio,c[:4])
        endpoint.cache_clear()
    counts.append(count)
print(f"n=1..{N}; tilt_nodes={len(A)}; cells={sum(counts)}; signed_checks={2*sum(counts)}")
print("cells_by_tilt=",counts)
print("max rational guard ratio=",maxratio)
