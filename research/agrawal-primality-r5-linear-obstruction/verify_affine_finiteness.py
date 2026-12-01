#!/usr/bin/env python3
from math import isqrt, prod
from random import Random

r=Random(91847)

def prime(q):
    return q>1 and all(q%i for i in range(2,isqrt(q)+1))

def power(q,n):
    # Independent five-coordinate cyclic implementation.
    def mul(a,b):
        c=[0]*5
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[(i+j)%5]=(c[(i+j)%5]+x*y)%q
        return c
    a=[q-1,1,0,0,0];z=[1,0,0,0,0]
    while n:
        if n&1:z=mul(z,a)
        n//=2
        if n:a=mul(a,a)
    return z

def fibonacci_pair(n,q):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%q
        d=(a*a+b*b)%q
        a,b=(c,d) if bit=='0' else (d,(c+d)%q)
    return a,b

def test(q, vals, forms):
    a,b=forms[0]
    m=prod(vals[1:])
    for eps in (-1,1):
        R=prod(c*(eps-b)+a*d for c,d in forms[1:])-a**(len(forms)-1)
        assert (a**(len(forms)-1)*(m-1)-R)%(q-eps)==0
        if eps==1:
            assert pow(5,abs(R),q)==1
        else:
            f,g=fibonacci_pair(2*abs(R),q)
            assert (2*g-f-2)%q==0
    rhs=[0]*5;rhs[0]=q-1;rhs[(q*m)%5]=(rhs[(q*m)%5]+1)%q
    assert power(q,q*m)==rhs

controls=0
for q in range(3,1000,2):
    if q%5 not in (2,3) or not prime(q):continue
    Hmax=q*q-1
    for k in range(2,6):
        # m=1 mod (10*(q^2-1)) forces the local test at q; nonprime
        # cofactors are intentional to exercise the local implication.
        vals=[q]+[1+10*Hmax*r.randrange(1,18) for _ in range(k-1)]
        t=r.randrange(-91,94);slopes=[r.randrange(1,1000) for _ in range(k)]
        forms=[(a,p-a*t) for a,p in zip(slopes,vals)]
        test(q,vals,forms)
        controls+=1
print(f'{controls} exact nonvacuous local congruences and fixed integer divisibility controls')
