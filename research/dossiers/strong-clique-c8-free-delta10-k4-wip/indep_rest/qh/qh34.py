import itertools, json, sys, collections
import networkx as nx
from qh43 import Qinfo
def has_c8(adj,N):
    for s in range(N):
        stack=[(s,1<<s,1)]
        # iterative dfs
        def dfs(u,mask,L):
            if L==8: return (adj[u]>>s)&1
            nb=adj[u]&~mask
            while nb:
                w=(nb&-nb).bit_length()-1; nb&=nb-1
                if w>s and dfs(w,mask|1<<w,L+1): return True
            return False
        if dfs(s,1<<s,1): return True
    return False
def dense(adj,N,edges):
    # any 7-set with >=18 edges
    for drop in itertools.combinations(range(N),N-7):
        d=set(drop)
        if sum(1 for a,b in edges if a not in d and b not in d)>=18: return True
    return False
res=[]
for l in open('q9all.g6'):
    G=nx.from_graph6_bytes(l.strip().encode())
    N=9; adj=[0]*N
    for a,b in G.edges(): adj[a]|=1<<b; adj[b]|=1<<a
    if max(G.degree(v) for v in G)>10: continue
    edges=list(G.edges())
    if has_c8(adj,N): continue
    if dense(adj,N,edges): continue
    res.append(G)
print('9-vertex connected C8-free dense-free e>=20:',len(res),collections.Counter(G.number_of_edges() for G in res))
nx.write_graph6
with open('q9.g6','wb') as f:
    for G in res: f.write(nx.to_graph6_bytes(G,header=False))
