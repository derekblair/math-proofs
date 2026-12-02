#!/usr/bin/env python3
"""Exhaustive tiny local lift tests plus actual C4-free OCT1 controls."""

def edge(u,v):
    return tuple(sorted((u,v)))

def graph(E,n):
    A=[set() for _ in range(n)]
    for x,y in E:
        A[x].add(y); A[y].add(x)
    return A

def paths(G,a,b):
    def dfs(P):
        if P[-1]==b:
            yield P
        else:
            for y in G[P[-1]]-set(P):
                yield from dfs(P+(y,))
    return list(dfs((a,)))

def cycles(G):
    C=[]
    def dfs(P):
        for y in G[P[-1]]:
            if y==P[0] and len(P)>=3 and P[1]<P[-1]:
                C.append(P)
            elif y>P[0] and y not in P:
                dfs(P+(y,))
    for a in range(len(G)):
        dfs((a,))
    return C

def even(C):
    return {len(c) for c in C if len(c)%2==0}

def cedges(C):
    return {edge(x,y) for x,y in zip(C,C[1:]+C[:1])}

a,t,z,w=0,1,4,5
domain=[(i,j) for i in range(4) for j in range(4,8)]
tested=through=avoid=common=0
for m in range(1<<len(domain)):
    R={e for i,e in enumerate(domain) if m>>i&1}
    G=graph(R,8)
    if any(len(G[v])!=2 for v in (a,t,z,w)): continue
    if G[a]&G[t] or len(G[z]&G[w])>1: continue
    E={len(p)-1 for p in paths(G,a,t)}
    T={len(p)-1 for p in paths(G,z,w)}
    Q=even(cycles(G))
    H=graph(R|{(z,w)},8)
    J=graph(R|{(a,t)},8)
    OH={len(p)-1 for p in paths(H,a,t) if len(p)%2==0}
    OJ={len(p)-1 for p in paths(J,z,w) if len(p)%2==0}
    assert OH==OJ
    assert {len(p)-1 for p in paths(H,a,t) if len(p)%2==1}==E
    assert {len(p)-1 for p in paths(J,z,w) if len(p)%2==1}==T
    star=even(cycles(graph(R|{(i,8) for i in (a,t,z,w)},9)))
    assert star==Q|{n+2 for n in E|T}
    f=lambda v:z if v==w else v
    F={edge(f(u),f(v)) for u,v in R}
    fus=even(cycles(graph(F|{(a,t)},8)))
    assert (T-{2})<=fus<=(Q|T)
    common+=bool(G[z]&G[w])
    for p in (a,t):
        u,v=sorted(G[p])
        if {u,v}!={z,w}:
            S=graph({e for e in R if p not in e}|{(u,v),(z,w)},8)
            candidates={len(c) for c in cycles(S) if len(c)%2==0 and {(u,v),(z,w)}<=cedges(c)}
            assert candidates=={len(q)-1 for q in paths(G,z,w) if p in q}
            through+=1
        if not G[z]&G[w]:
            u,v=sorted((f(u),f(v)))
            S=graph({e for e in F if p not in e}|{(u,v)},8)
            cand=even(cycles(S))
            Tsafe={len(q)-1 for q in paths(G,z,w) if p not in q}
            Qsafe=even([c for c in cycles(G) if p not in c])
            assert Tsafe<=cand<=(Tsafe|Qsafe)
            avoid+=1
    tested+=1
assert tested and common and avoid and through
print(f"exact small lift controls: {tested} cores ({common} common neighbor), {through} through and {avoid} avoid")

def connected(G,omit=None):
    R={omit}
    stack=[next(i for i in range(len(G)) if i!=omit)]
    while stack:
        u=stack.pop()
        if u not in R:
            R.add(u);stack.extend(G[u]-R)
    return len(R-{omit})==len(G)-(omit is not None)

for n in range(9,82,2):
    A=lambda i:i%n
    B=lambda i:n+i%n
    a,t,z,w=A(2),A(-2),B(2),B(-2)
    R={(A(i),B(i-d)) for i in range(n) for d in (0,1,3)}-{(a,z),(t,w)}
    G=graph(R,2*n)
    assert {v for v in range(2*n) if len(G[v])==2}=={a,t,z,w}
    assert not G[a]&G[t]
    assert all(len(G[i]&G[j])<2 for i in range(n) for j in range(i))
    f=lambda v:B(-v) if v<n else A(-(v-n))
    assert {edge(f(x),f(y)) for x,y in R}==R
    assert all(connected(G,v) for v in range(2*n))
    P=(a,B(1),A(1),B(0),A(0),B(-3),t)
    assert len(set(P))==7 and all(edge(i,j) in R for i,j in zip(P,P[1:]))
    assert all(edge(f(i),f(j)) in R for i,j in zip(P,P[1:]))
print("37 actual C4-free cubic OCT1 circulants: pair-swapping symmetry and explicit offset-two obstruction")
