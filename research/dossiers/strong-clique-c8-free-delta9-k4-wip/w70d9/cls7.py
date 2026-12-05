#!/usr/bin/env python3
"""cls7.py — classify all graphs on <= 7 vertices in the K4D9Q.Sound format (cores = [], th = 0, Emax = 1000, disc = false)
for cell (7,0) at Δ = 9 (Architecture B, DESIGN_REST_NEON §6.3; native, Neon review pending). Output cls7.json:
L[n] (n = 1..7) class row lists, W[n] (n = 2..7) per-parent witness lists [(N, j, σ)]."""
import json, itertools
import networkx as nx
from networkx.algorithms import isomorphism as iso
def adj(g, a, b):
    if a < b: return (g[b] >> a) & 1
    if b < a: return (g[a] >> b) & 1
    return 0
def dg(g, m, a): return sum(adj(g, a, b) for b in range(m) if b != a)
def tonx(g):
    m = len(g); X = nx.Graph(); X.add_nodes_from(range(m))
    X.add_edges_from((a, b) for b in range(m) for a in range(b) if adj(g, a, b)); return X
def inv(X): return (tuple(sorted(d for _, d in X.degree())), tuple(sorted(nx.triangles(X).values())))
L = {1: [[0]]}; W = {}
for n in range(1, 7):
    reps = []; bucket = {}; Wn = []
    for g in L[n]:
        ws = []
        for N in range(2 ** n):
            G = g + [N]
            if any(dg(G, n + 1, a) < dg(G, n + 1, n) for a in range(n)): continue
            X = tonx(G); k = inv(X); found = None
            for j in bucket.get(k, []):
                M = iso.GraphMatcher(reps[j][1], X)
                if M.is_isomorphic(): found = (j, [M.mapping[a] for a in range(n + 1)]); break
            if found is None:
                j = len(reps); reps.append((G, X)); bucket.setdefault(k, []).append(j); found = (j, list(range(n + 1)))
            ws.append((N, found[0], found[1]))
        Wn.append(ws)
    L[n + 1] = [r[0] for r in reps]; W[n + 1] = Wn
    print(n + 1, len(L[n + 1]), sum(len(w) for w in Wn))
json.dump({'L': L, 'W': W}, open('cls7.json', 'w'))
