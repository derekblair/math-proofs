#!/usr/bin/env python3
from fractions import Fraction as R
from collections import Counter
from itertools import permutations,combinations

def edge(u,v):return tuple(sorted((u,v)))
def tour(B,V):
    A={u:set()for u in V}
    for u,v in B:A[u].add(v);A[v].add(u)
    P=[V[0]];T=[]
    while P:
        u=P[-1]
        if A[u]:
            v=A[u].pop();A[v].remove(u);P.append(v)
        else:T.append(P.pop())
    assert len(T)==1+len(B) and T[0]==T[-1]
    return T

def run(n,E,h,group):
    B=set(E)
    S=B-{edge(h[i-1],h[i])for i in range(n)}
    assert len(S)*2==len(E)
    P=[(v,u)for v in range(n)for u in range(n)if edge(u,v)in B]
    LO={edge((u,v),(v,u))for u,v in E}
    HI={edge((v,u),(v,w))for v in range(n)for u,w in combinations(range(n),2)
        if edge(v,u)in B and edge(v,w)in B}
    T=tour(B,list(range(n)))[:-1]
    trans=frozenset(edge((v,T[i-1]),(v,T[(i+1)%len(T)])) for i,v in enumerate(T))
    def translate(X,g):
        return frozenset(edge((g[v],g[u]),(g[w],g[z])) for (v,u),(w,z) in X)
    first=frozenset({edge((u,v),(v,u))for u,v in S}|
                    {edge((v,u),(v,w))for v in range(n)
                     for u,w in [tuple(j for j in range(n)if edge(j,v)in S)]})
    second=frozenset(HI-trans)
    modes=[]
    for X in (first,second):
        orb=Counter()
        for g in group:
            assert {edge(g[u],g[v])for u,v in E}==B
            orb[translate(X,g)]+=1
        assert len(set(orb.values()))==1
        modes.append(orb)

    marg=Counter();N=0
    for pool,q in [(modes[0],R(2,9)),(modes[1],R(1,9)),({frozenset():1},R(2,3))]:
        for D in pool:
            for e in D:marg[e]+=q/len(pool)
            A=(LO|HI)-D
            t=tour(A,P)[:-1]
            d=Counter(t)
            assert set(t)==set(P) and all(i in [1,2] for i in d.values())
            if pool is modes[1]:assert set(d.values())=={1}
            visits={v:([(0,1)]if d[v]==1 else [(0,),(1,)])for v in P}
            out=[(v,x)for v in t for x in visits[v].pop()]
            assert len(set(out))==len(out)==2*len(P)
            for (u,i),(v,j) in zip(out,out[1:]+out[:1]):
                assert (i!=j) if u==v else edge(u,v) in A
            N+=1
    assert set(marg)==LO|HI and all(x==R(1,9)for x in marg.values())
    return len(group),*[len(m)for m in modes],len(marg),N
def main():
    print('K5: automorphisms, mode orbit sizes, marginals, literal expansions',
          *run(5,list(combinations(range(5),2)),list(range(5)),list(permutations(range(5)))))
    perms=[P+R for P in permutations(range(4))for R in permutations(range(4,8))]
    perms+= [P[4:]+P[:4] for P in perms]
    print('K4,4:',*run(8,[(i,j)for i in range(4)for j in range(4,8)],
                    [0,4,1,5,2,6,3,7],perms))
if __name__=='__main__':main()
