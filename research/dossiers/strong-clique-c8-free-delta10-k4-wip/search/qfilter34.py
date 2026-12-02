# Lemma QH for (3,4) residue Q's (native, Neon review pending). Q = C-graph of the T=4 part (may be disconnected:
# (K7-4)+K3). Outside vertices: Q-nbhd S with no two vertices joined by an 7-vertex path of C[Q] (else C8 with v).
# C-edge xa (x in U, a in W): S=N_Q(x), T=N_Q(a) such sets, S ∪ T a vertex cover of C[Q], and no p in S, p' in T,
# p != p', joined by a 6-vertex path. If no such (S,T): every x has n_x <= A. Violation needs sum n >= 50 - C_in - e(Q)
# with n_x <= 10 - deg_U(x): closed if 3*A < need or A < the forced minimum.
import itertools, json, networkx as nx
gs=[nx.from_graph6_bytes(l.strip().encode()) for l in open('dense/q_d7_9_20.g6')]
Qs=[(f'Q9_{i}_{g.number_of_edges()}',g) for i,g in enumerate(gs)]
K7=list(itertools.combinations(range(7),2)); seen=[]
for M in itertools.combinations(K7,4):
    g=nx.Graph(); g.add_nodes_from(range(7)); g.add_edges_from(set(K7)-set(M))
    if not nx.is_connected(g) or any(nx.is_isomorphic(g,h) for h in seen): continue
    seen.append(g); h=g.copy(); h.add_edges_from([(7,8),(7,9),(8,9)]); Qs.append((f'K7-4_{len(seen)}+K3',h))
def paths_k(g,k):
    P=set()
    def dfs(p,seen_):
        if len(p)==k:
            if p[0]<p[-1]: P.add(frozenset((p[0],p[-1])))
            return
        for w in g[p[-1]]:
            if w not in seen_: seen_.add(w); p.append(w); dfs(p,seen_); p.pop(); seen_.discard(w)
    for s in g.nodes(): dfs([s],{s})
    return P
out=[]
for name,g in Qs:
    V=list(g.nodes()); P7=paths_k(g,7); P6=paths_k(g,6)
    free=[frozenset(S) for r in range(0,len(V)+1) for S in itertools.combinations(V,r)
          if all(frozenset(pq) not in P7 for pq in itertools.combinations(S,2))]
    A=max(len(S) for S in free)
    E=list(g.edges()); cover=lambda X: all(a in X or b in X for a,b in E)
    ok=False
    for S in free:
        for T in free:
            if cover(S|T) and not any(p!=q and frozenset((p,q)) in P6 for p in S for q in T): ok=True; break
        if ok: break
    e=g.number_of_edges()
    # strongest F allowed: e(G[U]) <= e-20 ; need = 50 - e(G[U]) - e ; caps 10 - deg_U
    closed=(not ok) and all(3*A < 50-k-e for k in range(0,e-20+1)) 
    out.append((name,e,A,ok,closed))
print(sum(1 for o in out if o[4]),'closed of',len(out)); print([o for o in out if not o[4]][:12])
json.dump(out,open('qfilter34.json','w'))
