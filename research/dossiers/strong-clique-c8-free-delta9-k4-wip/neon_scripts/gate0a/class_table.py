# Neon gate-0A work, not a proof; native review pending
"""Produce detailed classification statistics for GATE0A.md Section (1)."""

import json
import itertools
import collections
import networkx as nx

with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

g0 = [o for o in orbits if o["g"] == 0]
gpos = [o for o in orbits if o["g"] > 0]

def get_info(o):
    G = nx.Graph()
    G.add_nodes_from(range(7))
    G.add_edges_from(o["GU_edges"])
    comps = sorted([G.subgraph(c) for c in nx.connected_components(G)],
                   key=lambda H: (-H.number_of_nodes(), -H.number_of_edges()))
    cliques = list(nx.find_cliques(G))
    omega = max(len(c) for c in cliques)
    iso = sum(1 for v in range(7) if G.degree(v) == 0)
    n_atcap = sum(1 for i in range(7) if o["m"][i] == o["cap"][i])
    min_m = min(o["m"])
    max_m = max(o["m"])
    n_m2 = sum(1 for x in o["m"] if x <= 2)
    # Check if K4 exists in G[U]
    has_k4 = omega >= 4
    # Check if K1,3 exists
    has_k13 = any(G.degree(v) >= 3 for v in range(7))
    # Check longest path in G[U]
    longest_p = 1
    for u in range(7):
        stack = [(u, 1 << u, 1)]
        while stack:
            cur, mask, d = stack.pop()
            if d > longest_p: longest_p = d
            for nxt in G.neighbors(cur):
                if not ((mask >> nxt) & 1):
                    stack.append((nxt, mask | (1 << nxt), d + 1))
    return dict(ncomp=len(comps), omega=omega, iso=iso, n_atcap=n_atcap,
                min_m=min_m, max_m=max_m, n_m2=n_m2, has_k4=has_k4,
                has_k13=has_k13, longest_p=longest_p)

infos = [get_info(o) for o in g0]

print("By number of connected components in G[U]:", collections.Counter(d["ncomp"] for d in infos))
print("By number of isolated vertices in G[U]:", collections.Counter(d["iso"] for d in infos))
print("By longest path in G[U]:", collections.Counter(d["longest_p"] for d in infos))
print("By number of vertices at cap (m_x == cap_x):", collections.Counter(d["n_atcap"] for d in infos))
print("By max(m):", collections.Counter(d["max_m"] for d in infos))
print("By min(m):", collections.Counter(d["min_m"] for d in infos))
print("Count with some m_x <= 2:", sum(1 for d in infos if d["n_m2"] > 0))
print("Count with max_m == 9 (isolated at cap):", sum(1 for d in infos if d["max_m"] == 9))

# Check how close existing Delta=10 lemmas (K4P_3set already ran, Class 5, Class 1) are:
# Almost-K4P: has K4 and a non-adj vertex v with min(R)>=2 or sum(R)==cap[v]
almost_k4p = 0
almost_c5 = 0
almost_c1 = 0
for o in g0:
    GU = {tuple(sorted(e)) for e in o["GU_edges"]}
    adj = [[False]*7 for _ in range(7)]
    for a, b in GU: adj[a][b] = adj[b][a] = True
    m, cap = o["m"], o["cap"]
    # almost K4P: K4 + v with 3 or 4 non-adj, min(R)>=1 and sum(R) >= cap[v]-2
    hit_k4 = False
    for K in itertools.combinations(range(7), 4):
        if all(adj[a][b] for a, b in itertools.combinations(K, 2)):
            for v in range(7):
                if v in K: continue
                nn = [k for k in K if not adj[v][k]]
                if len(nn) >= 3:
                    Rs = [max(0, min(m[k], m[v]) - 2) for k in nn]
                    if sum(Rs) >= cap[v] - 2:
                        hit_k4 = True
    if hit_k4: almost_k4p += 1
    # almost Class 5: v0 non-adj to a,b,c (a-b-c path), i1>=1 and i2>=1 (missing only max>=2 or Ra,Rc>=3,4)
    hit_c5 = False
    for v0 in range(7):
        for b in range(7):
            if b == v0 or adj[v0][b]: continue
            Rb = max(0, min(m[v0], m[b]) - 2)
            nbrs = [x for x in range(7) if x not in (v0, b) and adj[b][x] and not adj[v0][x]]
            for a, c in itertools.combinations(nbrs, 2):
                Ra = max(0, min(m[v0], m[a]) - 2)
                Rc = max(0, min(m[v0], m[c]) - 2)
                if Ra + Rb - cap[v0] >= 1 and Rb + Rc - cap[v0] >= 1:
                    hit_c5 = True
    if hit_c5: almost_c5 += 1
    # almost Class 1: K2 join 3K1 + K2 (F=1037) or supergraph (F=934, 801)
    hit_c1 = False
    for u5, u6 in GU:
        rem = [v for v in range(7) if v not in (u5, u6)]
        for u0, u1 in itertools.combinations(rem, 2):
            if not adj[u0][u1]: continue
            xs = [v for v in rem if v not in (u0, u1)]
            if all(not adj[u5][x] and not adj[u6][x] and adj[u0][x] and adj[u1][x] for x in xs):
                hit_c1 = True
    if hit_c1: almost_c1 += 1

print(f"Near-misses to Delta=10 lemmas: almost-K4P={almost_k4p}, almost-Class5 (i1,i2>=1 on P3)={almost_c5}, Class1-shape (K2v3K1+K2 subg)={almost_c1}")

# Structural families of the 50 F-classes (partition all 114 g=0 orbits cleanly)
fams = collections.defaultdict(list)
for idx, o in enumerate(g0):
    d = infos[idx]
    e = o["eGU"]
    w = d["omega"]
    if w == 5:
        fams["A: K5/K6-e dense core (omega=5)"].append(o)
    elif w == 4 and d["ncomp"] >= 2:
        fams["B: Disconnected K4-core (K4+K2+K1, K4+3K1, K4+P3, etc., omega=4)"].append(o)
    elif w == 4 and d["ncomp"] == 1:
        fams["C: Connected 7v with K4 (omega=4)"].append(o)
    elif w == 3 and d["ncomp"] >= 3:
        fams["D: Sparse 3+ components with K3 (K3+K3+K1, K3+P3+K1, K4-e+3K1, etc., omega=3)"].append(o)
    elif w == 3 and d["ncomp"] == 2:
        fams["E: 2-component with K3 (K2v3K1+K2, K1,3+K3, 5v/6v+K2/K1, omega=3)"].append(o)
    elif w == 3 and d["ncomp"] == 1:
        fams["F: Connected 7v triangle-rich (omega=3)"].append(o)
    else:
        fams["G: Triangle-free (omega=2: C4+3K1, K1,3+P3, P3+P3+K1, etc.)"].append(o)

print("\nPartition of 114 g=0 orbits into 7 structural families:")
for k, vs in sorted(fams.items()):
    fids = sorted({o["F_id"] for o in vs})
    print(f"  {k}: {len(vs)} orbits across {len(fids)} F-classes (F_ids={fids})")
