#!/usr/bin/env python3
"""Exhaustive toy product-channel uniqueness and projection checks."""
from itertools import combinations, product


def variants(w,p):
    yield w
    for i,a in enumerate(w):
        for b in range(p):
            if b!=a:yield w[:i]+(b,)+w[i+1:]


def linear_rank(rows,p):
    A=[list(x) for x in rows]; i=0
    if not A:return 0
    for j in range(len(A[0])):
        pivot=next((a for a in range(i,len(A)) if A[a][j]%p),None)
        if pivot is None:continue
        A[i],A[pivot]=A[pivot],A[i]
        inv=pow(A[i][j]%p,-1,p)
        A[i]=[x*inv%p for x in A[i]]
        for a in range(i+1,len(A)):
            v=A[a][j]%p
            A[a]=[(x-v*y)%p for x,y in zip(A[a],A[i])]
        i+=1
        if i==len(A):break
    return i


def poly_eval(co,p,a):
    return sum(c*pow(a,i,p) for i,c in enumerate(co))%p


def literal():
    p=5;n=3;m=3;pub=5
    out={}
    trials=0
    for mixed in product(range(p),repeat=4):
        pads,secret=mixed[:n],mixed[n]
        X=tuple(sum(c*pow(i,j,p) for i,c in enumerate(mixed))%p for j in range(m))
        outer=tuple(poly_eval(X,p,i) for i in range(pub))
        for u in variants(outer,p):
            for v in variants(pads,p):
                assert out.setdefault((u,v),secret)==secret
                trials+=1
    return trials,len(out)


def projections():
    profiles=0;checks=0
    p=17
    for n in range(2,6):
        for b in range(n-1):
            m=n-b
            for t in range(b+1,n+1):
                d=t-b; allvars=n+d
                src=[tuple(pow(i,j,p) for i in range(allvars)) for j in range(m)]
                S=[tuple(int(x==i) for x in range(allvars)) for i in range(n,allvars)]
                for h in range(2):
                    for f in range(2):
                        P=m+2*h+f
                        X=[tuple(sum(pow(a,j,p)*src[j][i] for j in range(m))%p
                                 for i in range(allvars)) for a in range(P)]
                        for kept in combinations(X,P-2*h-f):
                            for I in combinations(range(n),t):
                                K=[tuple(int(i==j) for j in range(allvars)) for i in I]
                                w=[*kept,*K]
                                assert linear_rank(w+S,p)==linear_rank(w,p)
                                checks+=1
                        profiles+=1
    return profiles,checks


def main():
    t,c=literal()
    z,q=projections()
    print(f'{t} exact simultaneous public-and-pad replacements checked, {c} received word pairs')
    print(f'{z} public error/erasure profiles and {q} exact effective-projection span checks')


if __name__=='__main__':main()
