#!/usr/bin/env python3
"""Check finite root-count arithmetic and independent homogeneous examples."""
from itertools import permutations, product
from functools import reduce
from math import gcd
from random import Random

def finite_obstructions():
    cases=0
    for p,q in permutations((3,4,5),2):
        for J in range(1,(p-1)//(p-2)+1):
            D=p*J+q
            for d in range((p-2)*J+q,p+q):
                assert D % d != 0, (p,q,J,d)
        for e in range(2,q+1):
            if q%e: continue
            n=1
            while p*n+q//e < p+q:
                J=e*n
                for m in (1,2):
                    D=p*J+q
                    k=(q+p-1)//p
                    lower=D-m*q-(2*J+2-m*k)+2
                    upper=(D-m*q)//e
                    assert lower>upper,(p,q,e,n,m,lower,upper)
                    cases+=1
                n+=1
    return cases

def examples():
    from sympy import Poly, expand, factor_list, symbols
    t=symbols('t')
    rng=Random(924005)
    checked=0; regimes=set()
    for p,q in permutations((3,4,5),2):
        for J in range(1,5):
            for k0,kI in product(range(J+1),repeat=2):
                P=expand(t**kI*(t+1)**(J-kI))
                # Homogeneous P vanishes at t=0 with order kI;
                # homogeneous Q vanishes at infinity with order k0.
                Q=(t+2)**(J-k0)
                assert Poly(P,t).gcd(Poly(Q,t)).degree()==0
                K,L=rng.randint(1,9),-rng.randint(1,9)
                D=p*J+q
                # Cancel homogeneous factors at both marked ends only after
                # recording the original total homogeneous degree.
                F=Poly(K*t**q*P**p-L*Q**p,t)
                mults=[u for _,u in factor_list(F)[1]]
                if F.degree()<D:mults.append(D-F.degree())
                e=reduce(gcd,[D]+mults)
                assert D//e>=p+q,(p,q,J,k0,kI,e)
                # This orientation's test roots are deliberately not always
                # canceled. Flip P/Q to exercise simultaneous cancellation.
                G=Poly(K*t**q*Q**p-L*P**p,t)
                ms=[u for _,u in factor_list(G)[1]]
                if G.degree()<D:ms.append(D-G.degree())
                e=reduce(gcd,[D]+ms)
                assert D//e>=p+q,(p,q,J,k0,kI,e)
                regimes.add((bool(k0),bool(kI)))
                checked+=2
    return checked,len(regimes)

if __name__=='__main__':
    print(f'{finite_obstructions()} exceptional cancellation rows excluded')
    import sys
    if '--examples' in sys.argv:
        n,m=examples()
        print(f'{n} exact homogeneous forms tested across {m} marked-end configurations')
