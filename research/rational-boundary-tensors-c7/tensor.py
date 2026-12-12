from itertools import combinations, product
from functools import cache
from random import Random
from engine import recover_tree,crt_scale
from width import components,eliminate
from math import prod

def plan(G,p):
    T=recover_tree(G,0,len(G))
    A=crt_scale(T,p)
    return A

class Compiled:
    def __init__(self,A,inherited=()):
        self.inherited=inherited
        self.dk=0; self.kids=None
        if A.n==1:return
        n=A.L.n
        self.dk=len(A.LR)
        l=tuple(tuple(x[:n]) for x in inherited)+tuple(tuple(x) for x,_ in A.LR)
        r=tuple(tuple(x[n:]) for x in inherited)+tuple(tuple(x) for _,x in A.LR)
        self.kids=(Compiled(A.L,l),Compiled(A.R,r))

def variable_elimination(F,B,J,D,p):
    F=list(F); free=frozenset(J)
    def scopes(F):
        return tuple(sorted(set(frozenset(s) for s,_ in F),key=lambda x:tuple(sorted(x))))
    B=frozenset(B)
    while B:
        def propose(x):
            s=tuple(sorted(set().union(*(set(y) for y,t in F if x in y))))
            H=[(y,t) for y,t in F if x not in y]+[(tuple(y for y in s if y!=x),None)]
            return max(len(s),eliminate(scopes(H),B-{x},free)),x
        _,x=min(propose(x) for x in B)
        used=[(s,t) for s,t in F if x in s]
        S=tuple(sorted(set().union(*(set(s) for s,t in used))-{x}))
        R={}
        for w in product(*(D[j] for j in S)):
            W=dict(zip(S,w))
            z=0
            for u in D[x]:
                W[x]=u
                z+=prod(t.get(tuple(W[j] for j in s),0) for s,t in used)
            R[w]=z%p
        F=[(s,t) for s,t in F if x not in s]+[(S,R)]
        B=B-{x}
    R={}
    for w in product(*(D[j] for j in J)):
        W=dict(zip(J,w))
        R[w]=prod(t.get(tuple(W[j] for j in s),0) for s,t in F)%p
    return R

def tensor(A,k,E,p,allowed=None):
    C=Compiled(A)
    # Carry list flags only as unary leaf filters; all edges unweighted.
    n=A.n
    if allowed is None:allowed=[set(range(n)) for i in range(k)]
    @cache
    def comps(S):
        return tuple(tuple(sorted(A)) for A in components(k,E,S))
    @cache
    def boundary(S):
        return tuple(j for j,(a,b) in enumerate(E) if (a in S)!=(b in S))
    @cache
    def table(N,S,off):
        J=boundary(S); W=len(N.inherited)
        if N.kids is None:
            if len(S)>1 or off not in allowed[S[0]]:return {}
            return {v:prod(N.inherited[q][0] for q in v)%p for v in product(range(W),repeat=len(J))}
        result={v:0 for v in product(range(W),repeat=len(J))}
        if not result:return result
        L,R=N.kids
        # Find left-child count from its basis shape when present, otherwise from saved host size.
        mid=N_size(L)
        for b in range(1<<len(S)):
            U=tuple(v for j,v in enumerate(S) if b>>j&1)
            V=tuple(v for j,v in enumerate(S) if not b>>j&1)
            B=tuple(j for j,(x,y) in enumerate(E) if (x in U and y in V) or (y in U and x in V))
            F=[(boundary(X),table(L,X,off)) for X in comps(U)]+[(boundary(X),table(R,X,off+mid)) for X in comps(V)]
            if any(not values for scope,values in F):continue
            D={**{j:range(W) for j in J},**{j:range(W,W+N.dk) for j in B}}
            z=variable_elimination(F,B,J,D,p)
            for old in result:result[old]=(result[old]+z[old])%p
        return result
    @cache
    def N_size(N):
        return 1 if N.kids is None else sum(N_size(x) for x in N.kids)
    return prod(table(C,S,0).get((),0) for S in comps(tuple(range(k))))%p

def literal(G,k,E,allowed):
    links=tuple(tuple(i for i,j in E if j==t) for t in range(k))
    def go(X):
        d=len(X)
        if d==k:return 1
        return sum(go(X+(v,)) for v in allowed[d] if all(X[x] in G[v] for x in links[d]))
    return go(())

if __name__=="__main__":
    rng=Random(763)
    p=1000003
    for _ in range(150):
        n=rng.randrange(2,7);k=rng.randrange(1,6)
        G=[set() for _ in range(n)]
        for i,j in combinations(range(n),2):
            if rng.randrange(2):G[i].add(j);G[j].add(i)
        E=tuple(q for q in combinations(range(k),2) if rng.randrange(2))
        allowed=[{i for i in range(n) if rng.randrange(4)} for j in range(k)]
        assert tensor(plan(G,p),k,E,p,allowed)==literal(G,k,E,allowed)%p
    print('PASS 150 independent literal list-hom counts versus ancestor interface DP')
