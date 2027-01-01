from itertools import combinations,product
from random import Random

class Node:
    def __init__(self,G,lo,hi):
        self.v=frozenset(range(lo,hi))
        if hi-lo<=1:
            self.kids=None
            return
        mid=(lo+hi)//2
        self.kids=Node(G,lo,mid),Node(G,mid,hi)
        U,V=(x.v for x in self.kids)
        def types(S,T):
            D={}
            for x in sorted(S):
                D.setdefault(frozenset(G[x]&T),set()).add(x)
            return [(frozenset(v),n) for n,v in D.items()]
        F,H=types(U,V),types(V,U)
        if len(F)<=len(H):
            self.tiles=F
        else:
            self.kids=self.kids[::-1]
            self.tiles=H

def inj_count(D,H,allowed=None):
    h=len(H)
    A=tuple(D.v if allowed is None else frozenset(v) for v in
            (range(h) if allowed is None else allowed))
    from functools import cache
    def go(N,S,P):
        # Clip unary masks to the current shore before memo lookup.
        return memo(N,S,tuple(P[i]&N.v for i in S))
    @cache
    def memo(N,S,PP):
        P=dict(zip(S,PP))
        if not S:return 1
        if len(S)>len(N.v) or any(not P[i]&N.v for i in S):return 0
        if N.kids is None:return 1
        a,b=N.kids
        z=0
        for t in range(1<<len(S)):
            U=tuple(i for j,i in enumerate(S) if t>>j&1)
            V=tuple(i for j,i in enumerate(S) if not t>>j&1)
            if len(U)>len(a.v) or len(V)>len(b.v):continue
            if not all(P[i]&a.v for i in U) or not all(P[i]&b.v for i in V):continue
            crossing=tuple((i,tuple(j for j in V if j in H[i])) for i in U)
            crossing=tuple((i,J) for i,J in crossing if J)
            for types in product(*(tuple((s,X) for s,X in N.tiles if s&P[i]) for i,_ in crossing)):
                T=P.copy()
                for (i,J),(s,X) in zip(crossing,types):
                    T[i]=P[i]&s
                    for j in J:T[j]=T[j]&X
                x=go(a,U,T)
                if x:z+=x*go(b,V,T)
        return z
    return go(D,tuple(range(h)),dict(enumerate(A)))

def gen(n,E):
    G=[set() for _ in range(n)]
    for x,y in E:G[x].add(y);G[y].add(x)
    return G

def count6(G):
    H=gen(6,((i,(i+1)%6) for i in range(6)))
    k=inj_count(Node(G,0,len(G)),H)
    assert k%12==0
    return k//12

def brute6(G):
    def visit(s,u,A):
        if len(A)==6:
            return int(s in G[u] and A[1]<A[-1])
        return sum(visit(s,v,(*A,v)) for v in G[u] if v>s and v not in A)
    return sum(visit(s,s,(s,)) for s in range(len(G)))

def bruteinj(G,H,P):
    def go(A):
        j=len(A)
        if j==len(H):return 1
        return sum(go(A+(v,)) for v in P[j] if
                   v not in A and all(A[i] in G[v] for i in H[j] if i<j))
    return go(())

if __name__=="__main__":
    rng=Random(1826)
    for k in range(200):
        n=rng.randrange(5,13);p=rng.randrange(101)
        G=gen(n,((x,y) for x,y in combinations(range(n),2) if rng.randrange(100)<p))
        assert count6(G)==brute6(G)
        nH=rng.randrange(1,7)
        H=gen(nH,((i,j) for i,j in combinations(range(nH),2) if rng.randrange(2)))
        P=[{x for x in range(n) if rng.randrange(3)} for _ in H]
        assert inj_count(Node(G,0,n),H,P)==bruteinj(G,H,P)
    K23=gen(5,((x,y) for x in range(2) for y in range(2,5)))
    assert count6(K23)==0
    assert all(y in K23[x] for x,y in zip((0,2,1,2,0,3),(2,1,2,0,3,0)))
    K8=gen(8,combinations(range(8),2))
    assert count6(K8)==28*60
    C6=gen(6,((i,(i+1)%6) for i in range(6)))
    assert count6(C6)==1
    print('PASS 200 literal C6 counts, 200 constrained general injections, and K2,3/K8/C6 controls')
