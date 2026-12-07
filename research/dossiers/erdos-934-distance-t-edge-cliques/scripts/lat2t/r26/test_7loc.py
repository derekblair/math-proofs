# Numerical check of agy's (7-loc) first inequality on girth->=6 test graphs (unverified claim; this is only a test):
#   sum_{u in N(v)} c7(u) >= 2 c7(v) + sum over edges ab with d(v,a) = d(v,b) = 4 of sum_i f_a(i) f_b(i).
# (Only this inequality is tested here. The clique condition, which turns the right side into R(v), is not.)
import networkx as nx, itertools, random, sys
sys.path.insert(0,'../r25')
from lemma24_test import greedy_girth
def c7(G,v):
    cnt=0
    def dfs(path):
        nonlocal cnt
        x=path[-1]
        if len(path)==7:
            if v in G[x]: cnt+=1
            return
        for y in G[x]:
            if y not in path: dfs(path+[y])
    dfs([v]); return cnt//2
for (n,d,s) in ((120,3,1),(150,6,3)):
    G=greedy_girth(n,d,6,s); G=G.subgraph(max(nx.connected_components(G),key=len)).copy()
    C={v:c7(G,v) for v in G}; D=dict(nx.all_pairs_shortest_path_length(G)); bad=0; tight=0
    for v in G:
        Nv=list(G[v]); rhs=2*C[v]
        for a,b in G.edges():
            if D[v][a]==4 and D[v][b]==4:
                fa=[sum(1 for y in G[a] if D[v][y]==3 and D[u][y]==2) for u in Nv]
                fb=[sum(1 for y in G[b] if D[v][y]==3 and D[u][y]==2) for u in Nv]
                rhs+=sum(x*y for x,y in zip(fa,fb))
        lhs=sum(C[u] for u in Nv)
        bad+=lhs<rhs; tight+=lhs==rhs
    print(f"n={n} maxdeg={d} girth={nx.girth(G)}: roots {G.number_of_nodes()}, (7-loc) first inequality violated at {bad}, tight at {tight}",flush=True)
