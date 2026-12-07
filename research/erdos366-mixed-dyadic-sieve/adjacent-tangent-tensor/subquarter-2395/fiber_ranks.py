#!/usr/bin/env python3
"""Finite-field lower bounds for Hermite rank at two toric fibre points."""
from math import gcd
from itertools import permutations, product
P=1201 # prime, P-1 divisible by 3,4,5

def rank(A):
    A=[row[:] for row in A]
    r=0
    for j in range(9):
        k=next((k for k in range(r,len(A)) if A[k][j]),None)
        if k is None:continue
        A[k],A[r]=A[r],A[k]
        s=pow(A[r][j],-1,P)
        A[r]=[(s*x)%P for x in A[r]]
        for k in range(r+1,len(A)):
            t=A[k][j]
            if t:A[k]=[(x-t*y)%P for x,y in zip(A[k],A[r])]
        r+=1
    return r

def certify():
    assert all(P%p for p in range(2,35))
    g=next(g for g in range(2,P) if all(pow(g,(P-1)//p,P)!=1 for p in (2,3,5)))
    total=0
    for p,q in permutations((3,4,5),2):
        ds=sorted(q*i+p*j for i,j in product(range(3),repeat=2))
        assert len(set(ds))==9
        max_contact=8
        det=0
        for b in range(1,q):
            a=pow(g,(P-1)//q*b,P)
            assert pow(a,q//gcd(q,b),P)==1 and a!=1
            for m,n in product(range(1,9),repeat=2):
                A=[[pow(u,k,P) for u in ds] for k in range(m)]
                A+=[[(pow(u,k,P)*pow(a,u,P))%P for u in ds] for k in range(n)]
                d=rank(A); total+=1
                if d==9:det+=1
                else:max_contact=max(max_contact,m+n)
        print(f'({p},{q}) fibre order {q}: max surviving contact {max_contact}; full-rank tests {det}')
    print('Total two-point Hermite ranks:',total)
if __name__=='__main__':certify()
