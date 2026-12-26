from itertools import combinations
from math import isqrt

for k in [2,4,7,10,16]:
    n=2+max(j for j in range(k+1) if j**3<=k)
    shared=[(0,-1,i) for i in range(2)]
    E0=(4,-1,0)
    core=[[(r,b,i) for r in range(4) for i in range(n)]+shared for b in range(k)]
    bagE=[[E0]+[(4,b,i) for i in range(k)] for b in range(k)]
    edges=set()
    for b in range(k):
        for u,v in combinations(core[b]+bagE[b],2):
            if u[0]!=v[0]:edges.add(tuple(sorted((u,v))))
    def edge(u,v):return tuple(sorted((u,v))) in edges
    # Each original edge has a literal completion within one of its bags.
    live=set()
    for b in range(k):
        bag=core[b]+bagE[b]
        for u,v in combinations(bag,2):
            if u[0]==v[0]:continue
            T={u[0]:u,v[0]:v}
            for z in bag:T.setdefault(z[0],z)
            assert len(T)==5 and all(edge(a,c) for a,c in combinations(T.values(),2))
            live.add(tuple(sorted((u,v))))
    assert live==edges
    # The structural four-role core is 2-connected.
    G={v:set() for bag in core for v in bag}
    for u,v in edges:
        if v[0]<4:G[u].add(v);G[v].add(u)
    for u in G:
        S={u}; q=[next(v for v in G if v!=u)]; S.update(q)
        for v in q:
            for w in G[v]-S:S.add(w);q.append(w)
        assert len(S)==len(G)
    chosen=[[(r,b,0) for r in range(4)]+[E0] for b in range(k)]
    gs=list(combinations(range(5),2))
    composite=0
    for g,h in combinations(gs,2):
        if set(g)&set(h):continue
        for i in range(k):
            for j in range(k):
                val=all(edge(chosen[i][a],chosen[j][b]) for a in g for b in h)
                assert val==(i==j)
        composite+=1
    wedges=0
    for g in gs:
        for r in set(range(4))-set(g):
            for i in range(k):
                for j in range(k):
                    val=all(edge(chosen[i][a],chosen[j][r]) for a in g)
                    assert val==(i==j)
            wedges+=1
    Full=Routed=0
    allE=set(v for row in bagE for v in row)
    for b in range(k):
        p=[v for v in core[b] if v not in shared]
        allowed={e for e in allE if any(edge(v,e) for v in p)}
        assert allowed==set(bagE[b])
        Full+=sum(edge(v,e) for v in core[b] for e in allE)
        Routed+=sum(edge(v,e) for v in core[b] for e in allowed)
    assert Full-Routed==2*k*k*(k-1) and composite==15 and wedges>=20
    print(k,n,len(edges),Full,Routed,composite,wedges)
