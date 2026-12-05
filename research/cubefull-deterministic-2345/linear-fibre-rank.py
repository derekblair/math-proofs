#!/usr/bin/env python3
"""Exact cyclotomic Hermite rank controls on the low linear-profile fibres."""
from itertools import permutations,product,combinations
from functools import lru_cache

P=1201
assert all(P%p for p in range(2,35))
G=next(g for g in range(2,P) if all(pow(g,(P-1)//p,P)!=1 for p in (2,3,5)))
profiles=[(1,j) for j in range(1,7)]+[(j,1) for j in range(2,7)]
TARGETS={(3,4):(3,6,7,12,13,14),(3,5):(3,5,7,9,15,16),
         (4,3):(3,5,9,10,11,15),(4,5):(4,5,7,9,15,16),
         (5,3):(3,5,9,10,11,15),(5,4):(4,6,7,12,13,14)}

def full(rows,width):
    A=[list(row) for row in rows]
    r=0
    for j in range(width):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        f=pow(A[r][j],-1,P)
        A[r]=[(f*x)%P for x in A[r]]
        for z in range(r+1,len(A)):
            t=A[z][j]
            if t:A[z][j:]=[(x-t*y)%P for x,y in zip(A[z][j:],A[r][j:])]
        r+=1
    return r==width

@lru_cache(None)
def cuts(k,n,cap):
    if not k:return ((),) if not n else ()
    return tuple((v,)+rr for v in range(max(1,n-(k-1)*cap),min(n-k+1,cap)+1)
                 for rr in cuts(k-1,n-v,cap))

def check(p,q,a,b):
    ds=sorted({q*i+p*j for i,j in product(range(a+1),range(b+1))})
    w=len(ds)
    d=q*a+p*b
    # For the cusp bound, no coincident exponent can be <= min(q*a,p*b).
    # Indices colliding differ by p and q respectively, so the
    # smallest coincident exponent is p*q.
    assert min(q*a,p*b)<p*q
    phi=pow(G,(P-1)//q,P)
    planes=[[[pow(e,k,P)*pow(phi,z*e,P)%P for e in ds] for k in range(w-1)] for z in range(q)]
    ntested=0
    for target in range(max(w-1,min(q*a,p*b)),d):
        valid=True
        for count in range(2,min(b,q)+1):
            for support in combinations(range(1,q),count-1):
                for mult in cuts(count,target+1,w-1):
                    mat=[row for z,m in zip((0,)+support,mult) for row in planes[z][:m]]
                    ntested+=1
                    if not full(mat,w):
                        valid=False
                        break
                if not valid:break
            if not valid:break
        if valid:return target,ntested
    return d,ntested

if __name__=='__main__':
    total=0
    for p,q in permutations((3,4,5),2):
        for a,b in profiles:
            cap,tests=check(p,q,a,b)
            assert cap==(TARGETS[p,q][b-1] if a==1 else 2*a+1)
            total+=tests
    print('ordered linear-profile fibres',6*len(profiles),'exact rank tests',total)
