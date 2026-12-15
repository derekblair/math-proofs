"""Exact direct cycles and unforced-turn test (standard library)."""
from itertools import combinations
from collections import Counter

def edges(G): return {tuple(sorted((x,y))) for x in range(len(G)) for y in G[x]}
def graph(n,es):
    G=[set() for _ in range(n)]
    for x,y in es:G[x].add(y);G[y].add(x)
    assert set(map(len,G))=={3}
    return G

def cycles(G,k):
    for start in range(len(G)):
        def go(P):
            v=P[-1]
            if len(P)==k:
                if start in G[v] and P[1]<P[-1]:yield tuple(P)
                return
            for w in G[v]:
                if w>start and w not in P:yield from go(P+[w])
        yield from go([start])
def cedges(C): return {tuple(sorted((x,y))) for x,y in zip(C,C[1:]+C[:1])}
def cert(G):
    E=edges(G)
    for g in range(3,len(G)+1):
        Cs=list(cycles(G,g))
        if Cs:break
    else: raise AssertionError("cubic graph acyclic")
    H=set().union(*(cedges(C) for C in Cs))
    turns=[set() for _ in G]
    for C in Cs:
        for i,v in enumerate(C):
            turns[v].add(frozenset((C[i-1],C[(i+1)%g])))
    unforced={(v,u) for v in range(len(G)) for u in G[v] if sum(u in t for t in turns[v])>=2}
    doubly={xy for xy in E if xy in unforced and xy[::-1] in unforced}
    if doubly:
        # Independently verify same-g witnesses sharing precisely e and a cycle of target length.
        e=next(iter(doubly)); through=[cedges(C) for C in Cs if e in cedges(C)]
        assert any(A&B=={e} for A,B in combinations(through,2))
    target=next(cycles(G,2*g-2),None)
    assert (not doubly) or target is not None
    assert H!=E or doubly
    if target is None:
        hd=Counter(x for xy in H for x in xy)
        assert all(any(v in C and any(hd[x]==2 for x in C) for C in Cs) for v in hd)
        assert len(E-H)*2*(2**(g//2+1)-1)>=len(G)
    return g,len(Cs),len(H),len(doubly),target is not None

def complete(n):
    yield from combinations(range(n),2)

def gp(n,k):
    return graph(2*n,[(i,(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]
                 +[(n+i,n+(i+k)%n) for i in range(n)])

def heawood():
    return graph(14,[(i,7+(i+a)%7) for i in range(7) for a in (0,1,3)])
def foster():
    sig=(17,-9,37,-37,9,-17)
    return graph(90,{tuple(sorted((v,(v+sig[v%6])%90))) for v in range(90)}
                   |{tuple(sorted((v,(v+1)%90))) for v in range(90)})
def truncK4():
    ordered=[(a,b) for a in range(4) for b in range(4) if a!=b]
    return graph(12,[(i,j) for i,(a,b) in enumerate(ordered)
                     for j,(c,d) in enumerate(ordered) if i<j and (a==c or (a==d and b==c))])

def labelled_cubic(n):
    G=[set() for _ in range(n)]
    d=[3]*n
    def visit(v):
        if v==n:yield G; return
        need=d[v]
        avail=[u for u in range(v+1,n) if d[u]>0]
        if need>len(avail):return
        if max(d[v:])>n-v-1:return
        for U in combinations(avail,need):
            for u in U: G[v].add(u);G[u].add(v);d[u]-=1
            yield from visit(v+1)
            for u in U: G[v].remove(u);G[u].remove(v);d[u]+=1
    yield from visit(0)

if __name__=='__main__':
    named=[('K4',graph(4,complete(4))),('K3,3',graph(6,[(i,j) for i in range(3) for j in range(3,6)])),
           ('cube',gp(4,1)),('Petersen',gp(5,2)),('dodecahedron',gp(10,2)),
           ('Heawood',heawood()),('Foster',foster()),('truncated K4',truncK4())]
    for nm,G in named:print(nm,cert(G),flush=True)
    for n in (4,6,8):
        out=Counter()
        for G in labelled_cubic(n):
            g,c,h,d,t=cert(G);out[g,h==3*n//2,t]+=1
        print('labelled',n,'count',sum(out.values()),'profile',sorted(out.items()),flush=True)
