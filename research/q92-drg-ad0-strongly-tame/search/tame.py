# Tameness checker for arXiv:2612.06772 Def 5.1 / Lemma 5.2.
import networkx as nx
from collections import deque
from networkx.algorithms.bipartite import hopcroft_karp_matching

def bfs(adj, s):
    n=len(adj); d=[-1]*n; d[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for w in adj[u]:
            if d[w]<0: d[w]=d[u]+1; q.append(w)
    return d

def layers(adj, x, y, dx, dist_from):
    """layers Gamma^i_x(y) for i in -1,0,1 (subsets of N(y)), plus helpers.
    dist_from(u) -> distance list from u."""
    D=dx[y]
    def parts(a,b,da):  # neighbours of b classified by distance to a
        st=[u for u in adj[b] if da[u]==D]; pl=[u for u in adj[b] if da[u]==D+1]
        return st,pl
    return D

def tame_at(adj, x, y, cache):
    def dist(u):
        if u not in cache: cache[u]=bfs(adj,u)
        return cache[u]
    if len(adj[x])!=len(adj[y]): return False, 'deg'
    dx=dist(x); dy=dist(y); D=dx[y]
    Sy=[u for u in adj[y] if dx[u]==D]; Py=[u for u in adj[y] if dx[u]==D+1]   # Gamma*_x(y), Gamma+_x(y)
    Sx=[u for u in adj[x] if dy[u]==D]; Px=[u for u in adj[x] if dy[u]==D+1]   # Gamma*_y(x), Gamma+_y(x)
    dd={u:dist(u) for u in adj[x]}   # distances from neighbours of x
    def dxy(u,v): return dd[u][v]    # u in N(x), v in N(y)
    # Gamma^{-1}
    Lm=[u for u in Sx if any(dxy(u,v)==D-1 for v in Sy)]
    Rm=[v for v in Sy if any(dxy(u,v)==D-1 for u in Sx)]
    L0=[u for u in Px if any(dxy(u,v)==D for v in Py)]
    R0=[v for v in Py if any(dxy(u,v)==D for u in Px)]
    s0x=set(L0); s0y=set(R0)
    Px1=[u for u in Px if u not in s0x]; Py1=[v for v in Py if v not in s0y]
    L1=[u for u in Px1 if any(dxy(u,v)==D+1 for v in Py1)]
    R1=[v for v in Py1 if any(dxy(u,v)==D+1 for u in Px1)]
    for i,(L,R) in zip((-1,0,1),((Lm,Rm),(L0,R0),(L1,R1))):
        if len(L)!=len(R): return False, f'size i={i} {len(L)}!={len(R)}'
        if not L: continue
        B=nx.Graph(); B.add_nodes_from(('L',u) for u in L); B.add_nodes_from(('R',v) for v in R)
        B.add_edges_from((('L',u),('R',v)) for u in L for v in R if dxy(u,v)==D+i)
        M=hopcroft_karp_matching(B, top_nodes=[('L',u) for u in L])
        if len(M)//2!=len(L): return False, f'no PM i={i} |L|={len(L)} matched={len(M)//2}'
    return True, ''

def check_graph(G, xs=None, per_distance=False):
    """G networkx graph. Check all pairs (x,y) for x in xs (default: vertex 0)."""
    nodes=list(G.nodes()); idx={v:i for i,v in enumerate(nodes)}
    adj=[[idx[w] for w in G[v]] for v in nodes]
    xs = [0] if xs is None else xs
    bad=[]; cache={}
    for x in xs:
        dx=bfs(adj,x); seen=set()
        for y in range(len(adj)):
            if y==x or dx[y]<0: continue
            if per_distance:
                if dx[y] in seen: continue
                seen.add(dx[y])
            ok,why=tame_at(adj,x,y,cache)
            if not ok: bad.append((nodes[x],nodes[y],dx[y],why))
    return bad
