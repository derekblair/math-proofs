#!/usr/bin/env python3
"""genq.py — classification data for K4D9Q (min-degree-deletion Q-completeness, cell (3,4) at Δ = 9; native, Neon review
pending). Mirrors K4D9Q.Defs exactly (rows, adjR, ec, dg, rej, witOK). Writes q34data.json:
cores C5 (A ≤ 5) and C6 (A = 6, only for e ≤ 21), class lists L[1..9] (row lists), and per step n -> n+1 the witness
lists (one per class of L[n], in order of N). Level 9 is run twice: (16..21, cores C5 ++ C6) and (22..22, cores C5)."""
import json, itertools, sys, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
def mem(S, i): return (S >> i) & 1 == 1
def adjR(g, a, b):
    if a < b: return mem(g[b] if b < len(g) else 0, a)
    if b < a: return mem(g[a] if a < len(g) else 0, b)
    return False
def ec(g, n): return sum(1 for b in range(n) for a in range(b) if adjR(g, a, b))
def dg(g, n, a): return sum(1 for b in range(n) if b != a and adjR(g, a, b))
def rej(n, th, Emax, g, N):
    G = g + [N]; e = ec(G, n + 1)
    if e < th or Emax < e: return True
    dn = dg(G, n + 1, n)
    return any(dg(G, n + 1, a) < dn for a in range(n))
def nxg(G, m):
    H = nx.Graph(); H.add_nodes_from(range(m)); H.add_edges_from((a, b) for b in range(m) for a in range(b) if adjR(G, a, b)); return H
def rows_of(H, m):
    return [sum(1 << a for a in range(b) if H.has_edge(a, b)) for b in range(m)]
def c8(H):
    m = H.number_of_nodes()
    def dfs(p):
        if len(p) == 8: return p if H.has_edge(p[-1], p[0]) else None
        for y in H[p[-1]]:
            if y > p[0] and y not in p:
                r = dfs(p + [y])
                if r: return r
        return None
    for s in range(m):
        r = dfs([s])
        if r: return r
    return None
# ---- cores (relabelled to 0..k-1)
def norm(es):
    vs = sorted({v for e in es for v in e}); r = {v: i for i, v in enumerate(vs)}
    return [len(vs), sorted((min(r[a], r[b]), max(r[a], r[b])) for a, b in es)]
C5, C6 = [], []
for l in open('cores.txt'):
    t = list(map(int, l.split())); A, k, m = t[:3]; es = [(t[3 + 2 * i], t[4 + 2 * i]) for i in range(m)]
    (C5 if A <= 5 else C6).append(norm(es))
def coreG(c):
    H = nx.Graph(); H.add_nodes_from(range(c[0])); H.add_edges_from(c[1]); return H
def findcore(H, cores):
    for ci, c in enumerate(cores):
        K = coreG(c)
        if K.number_of_nodes() > H.number_of_nodes(): continue
        for mp in GraphMatcher(H, K).subgraph_monomorphisms_iter():
            inv = {v: u for u, v in mp.items()}
            return ci, [inv[i] for i in range(c[0])]
    return None
def disc(H, m):
    comp = nx.node_connected_component(H, 0)
    if len(comp) == m: return None
    return sum(1 << v for v in comp)
def step(n, th, Emax, cores, Lp, disc_ok, L):
    """extend every class of Lp; L (list of (rows, nx graph, wl hash)) is extended in place"""
    W = []
    for g in Lp:
        w = []
        for N in range(2 ** n):
            if rej(n, th, Emax, g, N): continue
            G = g + [N]; m = n + 1; H = nxg(G, m)
            cy = c8(H) if m >= 8 else None
            if cy: w.append([N, ['c8', cy]]); continue
            fc = findcore(H, cores)
            if fc: w.append([N, ['core', fc[0], fc[1]]]); continue
            if disc_ok:
                S = disc(H, m)
                if S is not None: w.append([N, ['disc', S]]); continue
            h = nx.weisfeiler_lehman_graph_hash(H, iterations=3)
            for j, (rows, K, hk) in enumerate(L):
                if hk != h: continue
                gm = GraphMatcher(K, H)
                if gm.is_isomorphic():
                    mp = gm.mapping; w.append([N, ['cls', j, [mp[a] for a in range(m)]]]); break
            else:
                L.append((G[:], H, h)); w.append([N, ['cls', len(L) - 1, list(range(m))]])
        W.append(w)
    return W
if __name__ == '__main__':
    TH = {1: 0, 2: 1, 3: 2, 4: 4, 5: 6, 6: 8, 7: 10, 8: 13}
    BIG = 1000
    out = {'C5': C5, 'C6': C6, 'TH': TH, 'L': {}, 'W': {}}
    L = {1: [[0]]}
    for n in range(1, 8):
        Lnext = []
        W = step(n, TH[n + 1], BIG, C5, L[n], False, Lnext)
        L[n + 1] = [x[0] for x in Lnext]; out['W'][str(n + 1)] = W
        print('level', n + 1, 'classes', len(L[n + 1]), 'witnesses', sum(len(w) for w in W), flush=True)
    for tag, th, Emax, cores in [('9a', 16, 21, C5 + C6), ('9b', 22, 23, C5)]:
        Lnext = []
        W = step(8, th, Emax, cores, L[8], False, Lnext)
        L[tag] = [x[0] for x in Lnext]; out['W'][tag] = W
        print('level', tag, 'classes', len(L[tag]), 'witnesses', sum(len(w) for w in W), flush=True)
    out['L'] = {str(k): v for k, v in L.items()}
    json.dump(out, open('q34data.json', 'w'))
