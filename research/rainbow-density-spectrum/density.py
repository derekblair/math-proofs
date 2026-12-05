"""Exact selection and execution of integer shift plans exploiting color/vertex density."""
from fractions import Fraction
from core import count
from sparse_ref import integer as unequal

def ceil_root(n,k):
    l,r=0,max(1,n)
    while r-l>1:
        m=(l+r)//2
        if m**k<n:l=m
        else:r=m
    return r
def supports(colors,n):
    ds=[0]*n
    for C in colors:
        for u,v in C:ds[u]+=1;ds[v]+=1
    return max(map(len,colors),default=0),max(ds,default=0)
def plans(R):
    n=len(R)
    U=sum((Fraction(1,2*len(C)+1) for C in R),Fraction())
    P=[(U,'unequal',None,None,None)]
    for d in range(1,max(map(len,R),default=0)+1):
        S=[C for C in R if len(C)<=d];l=len(S)
        if not l:continue
        r,Delta=supports(S,n)
        # Maximum of the rounded scales, with deterministic constant 8.
        m1=8*max(ceil_root(r,2),ceil_root(r*Delta,3))
        m2=8*max(ceil_root(r,2),ceil_root(l*max(r,Delta),4))
        for tag,M in (('read',m1),('chaos',m2)):
            P.append((Fraction(l,M),tag,l//(100*M),M,(d,l,Delta)))
    return P
def solve(R,audit=False):
    if any(not C for C in R):return 0
    _,kind,b,M,_=max(plans(R))
    if kind=='unequal':return unequal(R,audit=audit)[0]
    return count(R,b,M,audit=audit)[0]
