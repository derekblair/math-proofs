#!/usr/bin/env python3
"""Exact small checks for fixed-commitment linear sketch boundaries."""
from fractions import Fraction
from itertools import combinations,product

P={1:0b11,2:0b111,3:0b1011,4:0b10011,5:0b100101}
def mult(x,y,m):
    a=0
    while y:
        if y&1:a^=x
        y>>=1;x<<=1
        if x>>m:x^=P[m]
    return a
def proj(x,k,d,s):
    m=max(k,d);v=0
    for a in s:
        v^=mult(a,x,m)
        x=mult(x,x,m)
    return v&((1<<k)-1)
def controls(k,d,rho):
    m=max(k,d); u=1<<m
    for a in range(1,u):
        assert len({mult(a,b,m) for b in range(u)})==u
    M=k+d; N=1<<(m*rho); mask=(1<<d)-1
    fam=[]; D=set()
    for s in product(range(u),repeat=rho):
        top=tuple(proj(1<<j,k,d,s) for j in range(d))
        # Rank k via the identity on the last k coordinates.
        table=tuple(proj(x&mask,k,d,s)^(x>>d) for x in range(1<<M))
        fam.append(table);D.add(top)
    if k>=d or rho==1: assert len(D)==N
    w=1<<M; ks=0
    for r in range(1,rho+2):
        if r>=3 and M>=6: continue
        for z in combinations(range(1,w),r):
            span={0}
            for x in z: span|={y^x for y in span}
            if len(span)!=(1<<r):continue
            p=sum(all(T[x]==0 for x in z) for T in fam)
            assert p*(1<<(k*min(r,rho)))<=N
            # If rank exceeds any possible kernel dimension, no collision.
            if r>d:assert p==0
            ks+=1
    return ks

def symbolic_arith_control():
    ans=0
    for q,k,d in product((2,3,4,5,7),range(1,12),range(1,12)):
        u=Fraction(q**max(0,d-k)-1,q**d-1)
        exact=(Fraction(1,q**k)-u)/(1-u)
        assert exact==Fraction(1,q**max(k,d))
        ans+=1
    return ans

def ambiguity():
    count=0
    for r,n,t in ((2,5,1),(2,5,2),(1,4,2),(2,4,1)):
        q=5; X=(1,)+(0,)*(n-1)
        C=[tuple(sum(v*pow(x,j,q) for j,v in enumerate(a))%q for x in range(n))
           for a in product(range(q),repeat=r)]
        outcomes=set()
        for B in combinations(range(n),t):
            outcomes.add(any(all(c[i]==X[i] for i in range(n) if i not in B) for c in C))
        assert outcomes=={True,False}
        count+=1
    return count

if __name__=='__main__':
    cases=((1,1,1),(1,4,1),(2,3,1),(2,3,2),(3,2,1),(3,2,2),(3,3,2),(4,1,1))
    print('Exact field/seed sketch configurations:',[(z,controls(*z)) for z in cases])
    print('Intersection-bound rational identities:',symbolic_arith_control())
    print('Exact honest-vector ambiguity fixtures:',ambiguity())
