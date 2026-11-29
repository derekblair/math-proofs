"""Exact finite Taylor-coefficient extraction with cancellation."""
from collections import defaultdict
from itertools import product
from math import factorial,prod
from random import Random

def mul(A,B,cap):
    C=defaultdict(int)
    for aa,ac in A.items():
        for ba,bc in B.items():
            r=tuple(a+b for a,b in zip(aa,ba))
            if all(a<=bd for a,bd in zip(r,cap)):C[r]+=ac*bc
    return dict(C)

def literal(P,M,cap):
    Q={(0,)*len(cap):1}
    for p,m in zip(P,M):
        for _ in range(m):Q=mul(Q,p,cap)
    return Q.get(cap,0)

def derivative(P,M,cap):
    z=(0,)*len(cap)
    D=[]
    for p,n in zip(P,M):
        R={(0,)*len(cap):1}
        non=[(a,v) for a,v in p.items() if a!=z and v]
        choices=[]
        for a,_ in non:
            choices.append(range(1+min(n,*[d//x for x,d in zip(a,cap) if x])))
        S=defaultdict(int)
        for C in product(*choices):
            k=sum(C)
            if k>n:continue
            expo=tuple(sum(c*a[j] for c,(a,_) in zip(C,non)) for j in range(len(cap)))
            if any(a>d for a,d in zip(expo,cap)):continue
            m=prod(range(n-k+1,n+1))//prod(factorial(c) for c in C)
            S[expo]+=m*p.get(z,0)**(n-k)*prod(v**c for c,(_,v) in zip(C,non))
        D.append(dict(S))
    A={z:1}
    for p in D:A=mul(A,p,cap)
    return A.get(cap,0)

if __name__=='__main__':
    g=Random(711902);checks=0
    for _ in range(160):
        k=g.randrange(1,4)
        cap=tuple(g.randrange(4) for _ in range(k))
        P=[]
        for i in range(g.randrange(1,4)):
            P.append({tuple(g.randrange(3) for _ in range(k)):g.randrange(-4,5) for _ in range(8)})
        M=[g.randrange(10) for _ in P]
        assert literal(P,M,cap)==derivative(P,M,cap)
        checks+=1
    print(checks,'bounded coefficient extractions, including missing constant terms and signed zeros')
