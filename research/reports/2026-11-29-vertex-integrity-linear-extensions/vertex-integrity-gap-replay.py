"""Independent exact gap-polynomial/Dirichlet replay for linear extensions."""
from itertools import combinations,product,permutations
from collections import defaultdict
from math import factorial
from fractions import Fraction
from functools import lru_cache
from random import Random

def closure(n,E):
    A=[set() for _ in range(n)]
    for i,j in E:
        if not 0<=i<n or not 0<=j<n:raise ValueError("invalid endpoint")
        A[i].add(j)
    for k in range(n):
        for i in range(n):
            if k in A[i]:A[i].update(A[k])
    if any(i in A[i] for i in range(n)):raise ValueError("cyclic order")
    return A

def hasse(A):
    return {(x,y) for x,S in enumerate(A) for y in S
            if not any(y in A[t] for t in S)}

def le(A,V):
    V=tuple(V)
    before={x:frozenset(y for y in V if x in A[y]) for x in V}
    @lru_cache(None)
    def go(V):
        if not V:return 1
        return sum(go(V-{x}) for x in V if not(V&before[x]))
    return go(frozenset(V))

def components(n,E,S):
    A=[set() for _ in range(n)]
    for x,y in E:
        if x in S or y in S:continue
        A[x].add(y);A[y].add(x)
    remain=set(range(n))-S
    out=[]
    while remain:
        R={min(remain)}
        while True:
            T=R|{y for x in R for y in A[x]}
            if T==R:break
            R=T
        out.append(tuple(sorted(R)));remain-=R
    return out

def gap(A,C,L):
    s=len(L);P=defaultdict(Fraction)
    opts=[range(max([j+1 for j,y in enumerate(L) if x in A[y]]+[0]),
                min([j for j,y in enumerate(L) if y in A[x]]+[s])+1) for x in C]
    for choices in product(*opts):
        if any(choices[i]>choices[j] for i,x in enumerate(C) for j,y in enumerate(C) if y in A[x]):continue
        F=[tuple(x for x,i in zip(C,choices) if i==j) for j in range(s+1)]
        nums=tuple(map(len,F));c=Fraction(1)
        for W in F:c*=Fraction(le(A,W),factorial(len(W)))
        P[nums]+=c
    return P

def replay(n,E,S):
    A=closure(n,E);H=hasse(A);s=len(S)
    C=components(n,H,S)
    cID={x:i for i,R in enumerate(C) for x in R}
    count=Fraction(0)
    for L in permutations(S):
        pos={x:i for i,x in enumerate(L)}
        if any(pos[x]>pos[y] for x in L for y in A[x] if y in pos):continue
        P={(0,)*(s+1):Fraction(1)}
        for R in C:
            Q=gap(A,R,L)
            W=defaultdict(Fraction)
            for i,a in P.items():
                for j,b in Q.items():W[tuple(x+y for x,y in zip(i,j))]+=a*b
            P=W
        # x,y cross-components comparable only via a fixed anchor between.
        for x,i in cID.items():
            for y in A[x]:
                if y in cID and cID[y]!=i:
                    assert any(a in A[x] and y in A[a] for a in S)
        for t,v in P.items():
            assert sum(t)==n-s
            c=v
            for a in t:c*=factorial(a)
            count+=c
    want=le(A,range(n))
    assert count.denominator==1 and count.numerator==want,(n,E,S,C,count,want)
    return tuple(sorted(set(map(len,C))))

def tests():
    counts=0;large=set();R=Random(8875)
    for n in range(5):
        C=list(combinations(range(n),2));seen=set()
        for bits in product((False,True),repeat=len(C)):
            E={e for e,j in zip(C,bits) if j}
            H=frozenset(hasse(closure(n,E)))
            if H in seen:continue
            seen.add(H)
            for S in product((False,True),repeat=n):
                large.update(replay(n,H,{i for i,b in enumerate(S) if b}));counts+=1
    families=0
    for n in range(5,10):
        for k in range(40):
            P=list(range(n));R.shuffle(P)
            m=R.randrange(min(4,n)+1);S=set(R.sample(P,m))
            V=[v for v in P if v not in S];parts=[];p=0
            while p<len(V):
                a=R.randint(1,3);parts.append(set(V[p:p+a]));p+=a
            E={(i,j) for i,j in combinations(P,2) if (i in S or j in S or any({i,j}<=X for X in parts))
               and R.randrange(5)<3}
            large.update(replay(n,E,S));counts+=1;families+=1
    assert {1,2,3}<=large
    print(counts,'exact gap-product linear-extension comparisons;',families,'random relabeled mixed orientations; component sizes',sorted(large))
tests()
