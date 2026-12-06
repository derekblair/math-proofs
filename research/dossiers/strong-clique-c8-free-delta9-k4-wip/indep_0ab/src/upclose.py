# INDEP0AB upclose.py -- completeness spot-test of genl lists: take random listed graphs, add a random edge or a new
# vertex; if the result is C8-free, Delta<=D, dense-free and above the level threshold, it MUST be isomorphic
# (networkx VF2, independent of genl's canonical form) to a listed graph.
import sys, random, itertools, collections
import networkx as nx
D = int(sys.argv[2]); TH = {9: 17, 10: 21, 11: 25} if D == 9 else {9: 19, 10: 23, 11: 27}
L = collections.defaultdict(list)
for l in open(sys.argv[1]):
    t = l.split(); n = int(t[0])
    if n < 9: continue
    ms = [int(x, 16) for x in t[2:2 + n]]
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from((i, j) for i in range(n) for j in range(i + 1, n) if ms[i] >> j & 1)
    L[(n, G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))].append(G)
def has_c8(G):
    n = G.number_of_nodes(); A = {v: set(G[v]) for v in G}
    for s in G:
        st = [(s, [s])]
        while st:
            v, p = st.pop()
            if len(p) == 8:
                if s in A[v]: return True
                continue
            for u in A[v]:
                if u > s and u not in p: st.append((u, p + [u]))
    return False
def dense(G):
    for S in itertools.combinations(G.nodes(), 7):
        if G.subgraph(S).number_of_edges() > 17: return True
    return False
rng = random.Random(11); keys = list(L.keys()); tested = found = 0; missing = 0
for _ in range(int(sys.argv[3])):
    k = rng.choice(keys); G = rng.choice(L[k]).copy(); n = G.number_of_nodes()
    if rng.random() < 0.5 or n == 11:
        a, b = rng.sample(range(n), 2)
        if G.has_edge(a, b): continue
        G.add_edge(a, b)
    else:
        d = rng.randint(1, 4); G.add_node(n)
        for b in rng.sample(range(n), d): G.add_edge(n, b)
    n2 = G.number_of_nodes(); e2 = G.number_of_edges()
    if n2 not in TH or e2 < TH[n2] or max(d for _, d in G.degree()) > D or has_c8(G) or dense(G): continue
    tested += 1
    key = (n2, e2, tuple(sorted(d for _, d in G.degree())))
    if any(nx.is_isomorphic(G, H) for H in L.get(key, [])): found += 1
    else: missing += 1; print('MISSING', n2, e2, sorted(G.edges()))
print('valid derived graphs tested %d, found in list %d, missing %d' % (tested, found, missing))
