# Round 25: stress-test Lemma 24.1 on explicit graphs.
# For every ordered pair (v, x) with d(v, x) = 4, check:
#   (a) k_v(x) = m_x(v) and m_v(x) = k_x(v), with
#       k_v(x) = #{u in N(v): d(u, x) = 3}  (also = #{branches i with f_x(i) >= 1}, f_x(i) = #{y in N(x) cap N3(v): d(u_i, y) = 2}),
#       m_v(x) = #{y in N(x): d(v, y) = 3};
#   (b) w_v(x) = #geodesics v..x = w_x(v), and w = sum_i f_x(i) (the profile's definition, girth >= 6);
#   (c) aggregate: sum over roots of n_(k,m,w) = sum over roots of n_(m,k,w).
import networkx as nx, random, itertools, sys
from collections import Counter
def check(G,name):
    D=dict(nx.all_pairs_shortest_path_length(G)); V=list(G); gi=nx.girth(G)
    ng={}
    def geo(v,x):
        key=(v,x)
        if key in ng: return ng[key]
        d=D[v][x]
        r=1 if d==0 else sum(geo(v,y) for y in G[x] if D[v][y]==d-1)
        ng[key]=r; return r
    agg=Counter(); npairs=0; bad=0
    for v in V:
        Nv=list(G[v])
        for x in V:
            if D[v].get(x)!=4: continue
            npairs+=1
            k=sum(1 for u in Nv if D[u][x]==3)
            m=sum(1 for y in G[x] if D[v][y]==3)
            f=[sum(1 for y in G[x] if D[v][y]==3 and D[u][y]==2) for u in Nv]
            kb=sum(1 for t in f if t>=1)
            kx=sum(1 for u in G[x] if D[u][v]==3); mx=sum(1 for y in G[v] if D[x][y]==3)
            w=geo(v,x); wx=geo(x,v)
            ok=(k==mx and m==kx and w==wx and k==kb and (gi<6 or w==sum(f)))
            if not ok:
                bad+=1
                if bad<4: print("  FAIL",name,v,x,k,m,w,kx,mx,wx,kb,sum(f))
            agg[(k,m,w)]+=1
    asym=sum(abs(agg[t]-agg[(t[1],t[0],t[2])]) for t in agg)
    print(f"{name}: n={G.number_of_nodes()} girth={gi} pairs(d=4)={npairs} pointwise_fail={bad} aggregate_asym={asym} types={len(agg)}",flush=True)
    return bad==0 and asym==0
def pg2(q):
    # Incidence graph of PG(2,q) for prime q.
    pts=set()
    for a,b,c in itertools.product(range(q),repeat=3):
        if (a,b,c)==(0,0,0): continue
        f=next(t for t in (a,b,c) if t); inv=pow(f,q-2,q); pts.add(tuple(t*inv%q for t in (a,b,c)))
    pts=sorted(pts); G=nx.Graph()
    for i,p in enumerate(pts):
        for j,l in enumerate(pts):
            if sum(x*y for x,y in zip(p,l))%q==0: G.add_edge(('p',i),('l',j))
    return G
def greedy_girth(n,d,g,seed):
    # Random graph with max degree d and girth >= g, built by greedy random edge insertion.
    rnd=random.Random(seed); G=nx.empty_graph(n); cand=list(itertools.combinations(range(n),2)); rnd.shuffle(cand)
    for a,b in cand:
        if G.degree(a)<d and G.degree(b)<d:
            try: dd=nx.shortest_path_length(G,a,b)
            except nx.NetworkXNoPath: dd=10**9
            if dd>=g-1: G.add_edge(a,b)
    return G
def gq22():
    # GQ(2,2) = W(2) incidence graph: points = 2-subsets of [6], lines = synthemes; girth 8.
    P=list(itertools.combinations(range(6),2)); L=set()
    for a in P:
        for b in P:
            if set(a)&set(b): continue
            c=tuple(sorted(set(range(6))-set(a)-set(b))); L.add(tuple(sorted([a,b,c])))
    G=nx.Graph()
    for l in L:
        for p in l: G.add_edge(('p',p),('l',l))
    return G
allok=True; rnd=random.Random(7)
for q in (2,3,5):
    G=pg2(q); allok&=check(G,f"PG(2,{q})")
    H=G.copy(); E=list(H.edges()); rnd.shuffle(E); H.remove_edges_from(E[:len(E)//5])
    H=H.subgraph(max(nx.connected_components(H),key=len)).copy(); allok&=check(H,f"PG(2,{q}) minus 20% edges")
allok&=check(gq22(),"GQ(2,2) incidence")
for (n,d,s) in ((120,3,1),(300,3,2),(200,6,3),(433,6,4)):
    G=greedy_girth(n,d,6,s); G=G.subgraph(max(nx.connected_components(G),key=len)).copy()
    allok&=check(G,f"random girth>=6 maxdeg {d} n={n} degs {sorted(Counter(dict(G.degree()).values()).items())}")
G=nx.random_regular_graph(4,150,seed=5); allok&=check(G,"random 4-regular (no girth condition)")
print("ALL OK" if allok else "FAILURES")
