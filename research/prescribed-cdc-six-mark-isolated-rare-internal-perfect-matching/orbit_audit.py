"""Independent finite Burnside census and the five-path quotient check."""
from itertools import combinations,permutations
from math import factorial,prod
from collections import Counter
from pathlib import Path

def type_of(P):
    S=set(range(len(P)));M=[]
    while S:
        x=min(S);n=0
        while x in S:S.remove(x);n+=1;x=P[x]
        M.append(n)
    return tuple(sorted(M))

def centralizer(T):
    return prod(n**m*factorial(m) for n,m in Counter(T).items())

def pairs():
    E=list(combinations(range(5),2))
    return [tuple(E.index(tuple(sorted((P[a],P[b])))) for a,b in E)
            for P in permutations(range(5))]

def read(P):
    lines=iter(Path(P).read_text().splitlines())
    n=int(next(lines))
    for j in range(n):
        E=[tuple(map(int,next(lines).split())) for _ in range(7)]
        p=tuple(map(int,next(lines).split()))
        m=int(next(lines))
        M=[tuple(map(int,next(lines).split())) for _ in range(m)]
        yield E,p,M

def getQuotient(E,V):
    rare=[(a,b) for a,b,q in E if q]
    non=[(a,b) for a,b,q in E if not q]
    assert sorted(v for e in rare for v in e)==list(range(8))
    R={v:v for v in range(8)}
    for a,b in non:
        assert R[a]!=R[b]
        rr=R[b]
        for v in range(8):
            if R[v]==rr:R[v]=R[a]
    assert len(set(R.values()))==5
    tags=Counter(R[u] for u in V)
    assert sorted(tags.values())==[2]*5
    Q=[(R[a],R[b]) for a,b in rare]
    assert all(a!=b for a,b in Q)
    assert len({tuple(sorted(e)) for e in Q})==4
    deg=sorted(Counter(v for e in Q for v in e).values())
    names={(1,1,2,2,2):'path',(1,1,1,2,3):'T',(1,1,1,1,4):'star'}
    return names[tuple(deg)]

def audit(P):
    C=Counter(map(type_of,pairs()))
    N=[]
    types=[]
    for E,V,M in read(P):
        D=Counter(map(type_of,M));N.append(sum(C[t]*D[t]*centralizer(t) for t in D)//(120*len(M)))
        assert sum(C[t]*D[t]*centralizer(t) for t in D)%(120*len(M))==0
        assert all(set(f)==set(range(10)) for f in M)
        assert all(tuple(f[g[i]] for i in range(10)) in M for f in M for g in M)
        types.append(getQuotient(E,V))
    assert N==[3780,3792,1920,962]
    assert Counter(types)==Counter({'path':1,'T':2,'star':1})
    print('independent Burnside role orbits',N,'and exact five-path quotient types',types)

if __name__=='__main__': audit(Path(__file__).with_name('SHAPES.txt'))
