#!/usr/bin/env python3
from itertools import combinations,product
from fractions import Fraction as R
from collections import Counter

def edge(x,y):return tuple(sorted((x,y)))
def test(n,E,cycle):
    I=[[i for i,e in enumerate(E)if v in e]for v in range(n)]
    P=[(v,i)for v in range(n)for i in I[v]]
    low=[edge((u,i),(v,i))for i,(u,v)in enumerate(E)]
    high=[set(edge((v,i),(v,j))for i,j in combinations(I[v],2)) for v in range(n)]
    B=set(low).union(*high)
    p=R(1,9)
    U=[set(low[i]for i in S)|
       {edge((v,i),(v,j))for v in range(n)for i,j in [list(S&set(I[v]))]}
       for S in ([{2*j+b[j] for j in range(n)} for b in product(range(2),repeat=n)]
                 if cycle else list(map(set,combinations(range(4),2))))]
    if cycle:
        V=[]
        for b in product(range(2),repeat=n):
            if not sum(b)%2:continue
            keep={edge((v,2*((v-1)%n)+a),(v,2*v+(a^b[v])))for v in range(n)for a in range(2)}
            V.append(set.union(*high)-keep)
    else:
        V=[set().union(*(
            {edge((v,i),(v,j))for i,j in combinations([i for i in I[v]if i!=a[v]],2)}
            for v in range(n)))for a in product(range(4),repeat=n)]
    q1=2*p;q2=p if cycle else 4*p/3
    C=Counter()
    literal=0
    for pool,prob in [(U,q1),(V,q2),([set()],1-q1-q2)]:
        for D in pool:
            C.update({e:prob/len(pool) for e in D})
            A={v:set()for v in P}
            for x,y in B-D:A[x].add(y);A[y].add(x)
            d={v:len(A[v])for v in P}
            assert all(a in (2,4)for a in d.values())
            if cycle and pool is V:assert set(d.values())=={2}
            stack=[P[0]];tour=[]
            while stack:
                v=stack[-1]
                if A[v]:
                    w=A[v].pop();A[w].remove(v);stack.append(w)
                else:tour.append(stack.pop())
            assert len(tour)==1+len(B-D)
            packs={v:([(0,1)] if d[v]==2 else [(0,),(1,)])for v in P}
            out=[(v,x)for v in tour[:-1]for x in packs[v].pop()]
            assert len(set(out))==len(out)==2*len(P)
            assert all(v==w or edge(v,w) in B-D for (v,x),(w,y)in zip(out,out[1:]+out[:1]))
            literal+=1
    assert set(C)==B and all(q==p for q in C.values())
    assert 2*p==(1-p)/4
    return len(B),literal

if __name__=='__main__':
    r=[test(2,[(0,1)]*4,False)]+[test(n,[(j,(j+1)%n)for j in range(n)for _ in range(2)],True)for n in (3,4,7)]
    print(r,"exact edge marginals and literal Hamiltonian cycles; totals",*[sum(a)for a in zip(*r)])
