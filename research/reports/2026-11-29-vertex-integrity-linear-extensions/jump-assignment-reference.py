"""Literal jump minima and selected Hasse adjacency witnesses; stdlib only."""
from itertools import combinations,product
from functools import lru_cache
from random import Random

def tc(n,E):
    E=set(E)
    if any(not(0<=a<n and 0<=b<n) for a,b in E):raise ValueError("bad endpoint")
    G=[0]*n
    for u,v in E:G[u]|=1<<v
    for k in range(n):
        for u in range(n):
            if G[u]>>k&1:G[u]|=G[k]
    if any(G[u]>>u&1 for u in range(n)):raise ValueError("not a strict DAG")
    return tuple(G)

def hasse(n,E):
    G=tc(n,E)
    return tuple((u,v) for u in range(n) for v in range(n) if G[u]>>v&1 and
           not any(G[u]>>w&1 and G[w]>>v&1 for w in range(n)))

def ext(n,E):
    reach=tc(n,E);pred=[sum(1<<u for u in range(n) if reach[u]>>v&1) for v in range(n)]
    def gen(mask,P):
        if len(P)==n:yield P;return
        for v in range(n):
            if not(mask>>v&1) and not(pred[v]&~mask):
                yield from gen(mask|1<<v,P+(v,))
    return gen(0,())

def bump_set(G,L):
    return frozenset((x,y) for x,y in zip(L,L[1:]) if G[x]>>y&1)

def max_dp(n,E):
    G=tc(n,E);pred=[sum(1<<u for u in range(n) if G[u]>>v&1) for v in range(n)]
    @lru_cache(None)
    def dp(mask,last):
        if mask==(1<<n)-1:return 0,1
        best=-1;count=0
        for v in range(n):
            if mask>>v&1 or pred[v]&~mask:continue
            bonus=int(last<n and bool(G[last]>>v&1))
            b,c=dp(mask|1<<v,v);b+=bonus
            if b>best:best,count=b,c
            elif b==best:count+=c
        return best,count
    return dp(0,n)

def compress(n,E,S):
    E=set(E);S=set(S)
    if not S<=E:raise ValueError("not Hasse subset")
    incoming={};outgoing={}
    for a,b in S:
        if a in outgoing or b in incoming:return None
        outgoing[a]=b;incoming[b]=a
    paths=[]
    for v in range(n):
        if v in incoming:continue
        P=[v]
        while P[-1] in outgoing:P.append(outgoing[P[-1]])
        paths.append(tuple(P))
    if sum(map(len,paths))!=n:return None
    cls={v:j for j,P in enumerate(paths) for v in P}
    strict={(cls[a],cls[b]) for a,b in E-S}
    try:tc(len(paths),strict)
    except ValueError:return None
    return paths,strict

def subsets(A):
    return (frozenset(A[i] for i in range(len(A)) if K>>i&1) for K in range(1<<len(A)))

def audit_subsets(n,E):
    H=hasse(n,E)
    G=tc(n,H)
    orders=list(ext(n,H));B={L:bump_set(G,L) for L in orders}
    assert all(S<=set(H) for S in B.values())
    best=max(map(len,B.values()));count=sum(len(S)==best for S in B.values())
    assert max_dp(n,H)==(best,count)
    compressed_count=0
    for S in subsets(H):
        literal={L for L,P in B.items() if S<=P}
        C=compress(n,H,S)
        assert bool(literal)==(C is not None),(H,S,literal,C)
        if C is not None:
            paths,A=C
            expansions={sum((paths[j] for j in P),()) for P in ext(len(paths),A)}
            assert expansions==literal,(H,S,expansions,literal)
            if len(S)==best:compressed_count+=len(expansions)
    assert compressed_count==count
    return 1<<len(H)

def triple(n,E):
    H=hasse(n,E)
    A=tuple((3*x+j,3*x+j+1) for x in range(n) for j in (0,1))+tuple((3*x,3*y+2) for x,y in H)
    assert set(hasse(3*n,A))==set(A)
    b,c=max_dp(3*n,A)
    expected=list(ext(n,H))
    assert (b,c)==(2*n,len(expected)),(E,b,c,expected)
    moves=n-1 if n else 0
    assert max(0,3*n-1)-b==moves
    internal=frozenset((3*x+j,3*x+j+1) for x in range(n) for j in (0,1))
    paths,strict=compress(3*n,A,internal)
    order={path[0]//3:i for i,path in enumerate(paths)}
    assert strict=={(order[x],order[y]) for x,y in H}
    assert {sum((paths[j] for j in q),()) for q in ext(n,strict)}=={
        tuple(3*x+i for x in L for i in range(3)) for L in expected}
    if n<=3:
        G=tc(3*n,A);maximizers=set()
        for L in ext(3*n,A):
            S=bump_set(G,L)
            assert len(S)<=2*n
            if len(S)==2*n:
                assert S==internal
                maximizers.add(L)
        assert maximizers=={tuple(3*x+i for x in L for i in range(3)) for L in expected}

if __name__=='__main__':
    for n,E in [(1,[(0,0)]),(2,[(0,1),(1,0)]),(3,[(0,1),(1,2),(2,0)]),(2,[(1,2)])]:
        for fun in (tc,hasse,triple):
            try:fun(n,E)
            except ValueError:pass
            else:raise AssertionError((fun,n,E))
    subset_instances=0;subset_count=0;triples=0
    for n in range(6):
        Hs={hasse(n,E) for E in subsets(tuple(combinations(range(n),2)))}
        for E in Hs:
            subset_count+=audit_subsets(n,E);subset_instances+=1
            triple(n,E);triples+=1
    rng=Random(42053)
    for n in (6,7,8):
        for _ in range(16):
            P=list(range(n));rng.shuffle(P)
            E=[(x,y) for x,y in combinations(P,2) if rng.random()<rng.choice((.2,.45,.8))]
            triple(n,E);triples+=1
    # Required, versus exact: no selected edge in a two-chain is feasible,
    # while every order of this poset actually realizes its lone edge.
    assert compress(2,[(0,1)],[]) is not None
    assert [bump_set(tc(2,[(0,1)]),L) for L in ext(2,[(0,1)])]==[frozenset({(0,1)})]
    print('verified',subset_count,'required adjacency subsets on',subset_instances,'posets;',
          triples,'triple lifts; malformed cycles/loops rejected')
