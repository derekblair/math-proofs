# Neon gate-0B work, not a proof; native review pending
"""Measure delta>=4 graphs, SC-cut / SCCyc pruning at 9v/10v/11v, Aut(R) orbit reduction,
and 9v NO-QH tree sizes (baseline vs dense7/c9/sc_cut pruning)."""

import itertools
import math
import subprocess
import time
from collections import Counter
import networkx as nx
from explore import (
    run_genc8d7, adj_masks, path_len_masks, graph_sc_cut, qh_25, deg9_sat_edge,
    pair_sc_cut, min_vc_ge2_sub
)

def find_cycle_ge9(G):
    """Return a simple cycle of length >= 9 (if any) in G."""
    n, adj = adj_masks(G)
    for comp in nx.biconnected_components(G):
        if len(comp) < 9:
            continue
        vs = sorted(comp)
        idx = {v: i for i, v in enumerate(vs)}
        m = len(vs)
        sadj = [0] * m
        for u in vs:
            for v in G.neighbors(u):
                if v in idx:
                    sadj[idx[u]] |= 1 << idx[v]
        for s in range(m - 8):
            hi_mask = ~((1 << (s + 1)) - 1) & ((1 << m) - 1)
            nbrs = sadj[s] & hi_mask
            if nbrs.bit_count() < 2:
                continue
            tmp = nbrs
            while tmp:
                lsb = tmp & -tmp
                w1 = lsb.bit_length() - 1
                tmp ^= lsb
                # stack: (curr, visited_mask, path_tuple)
                st = [(w1, (1 << s) | lsb, (s, w1))]
                while st:
                    x, mk, path = st.pop()
                    if len(path) >= 8:
                        close = sadj[x] & nbrs & ~mk & ~((1 << (w1 + 1)) - 1)
                        if close:
                            y = (close & -close).bit_length() - 1
                            cyc = [vs[v] for v in path + (y,)]
                            if len(cyc) >= 9:
                                return cyc
                    nxt = sadj[x] & ~mk & hi_mask
                    while nxt:
                        l2 = nxt & -nxt
                        y = l2.bit_length() - 1
                        nxt ^= l2
                        st.append((y, mk | l2, path + (y,)))
    return None

def count_aut_orbits_attach(G, d_min, d_max):
    """Count raw subsets N of size d_min..d_max vs Aut(G)-orbit representatives."""
    n = G.number_of_nodes()
    auts = [p for p in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
    # Represent auts as tuples perm[i] = image of i
    perms = [tuple(p[i] for i in range(n)) for p in auts]
    raw = 0
    orbs = set()
    for d in range(d_min, d_max + 1):
        for comb in itertools.combinations(range(n), d):
            raw += 1
            canon = min(tuple(sorted(pm[v] for v in comb)) for pm in perms)
            orbs.add(canon)
    return raw, len(orbs)

g9 = run_genc8d7(9, 19, 30, connected=False)
g10 = run_genc8d7(10, 22, 30, connected=False)
g11 = run_genc8d7(11, 25, 40, connected=False)

for name, gs, emin in [("9v", g9, 19), ("10v", g10, 22), ("11v", g11, 25)]:
    d4 = []
    sc_cnt = 0
    cyc_cnt = 0
    sc_only = 0
    surv = []
    for idx, g in enumerate(gs):
        md = min(d for _, d in g.degree())
        if md >= 4:
            d4.append((idx, g.number_of_edges(), nx.is_connected(g), sorted((d for _, d in g.degree()), reverse=True)))
        sc = graph_sc_cut(g)
        cyc = find_cycle_ge9(g)
        if sc is not None:
            sc_cnt += 1
        if cyc is not None:
            cyc_cnt += 1
        if sc is not None or cyc is not None:
            sc_only += 1
        else:
            surv.append(g)
    print(f"=== {name} (total={len(gs)}) ===", flush=True)
    print(f"  delta>=4 graphs: {len(d4)}")
    for row in d4:
        print(f"    idx={row[0]} e={row[1]} conn={row[2]} degs={row[3]}")
    print(f"  killed by SC-cut: {sc_cnt}, by SCCyc(>=9): {cyc_cnt}, by either: {sc_only}, remaining: {len(surv)}")
    print(f"  remaining by e: {dict(sorted(Counter(g.number_of_edges() for g in surv).items()))}")
    if name == "9v":
        s9_surv = surv
    elif name == "10v":
        s10_surv = surv
    elif name == "11v":
        s11_surv = surv

# Compute exact attachment counts:
# (a) ALL 9v (397) -> 10v (e>=22, d in [max(0, 22-e)..3]): raw vs Aut-orbit
# (b) SC/SCCyc-surviving 9v -> 10v: raw vs Aut-orbit
# (c) ALL 10v (344) -> 11v (e>=25, d in [max(0, 25-e)..3]): raw vs Aut-orbit
# (d) SC/SCCyc-surviving 10v -> 11v: raw vs Aut-orbit
print("\n=== Attachment counts (including d=0 when e_prev >= e_next!) ===", flush=True)
for label, gs, target_e in [
    ("9v->10v ALL (397)", g9, 22),
    ("9v->10v SC+Cyc-surv", s9_surv, 22),
    ("10v->11v ALL (344)", g10, 25),
    ("10v->11v SC+Cyc-surv", s10_surv, 25),
]:
    tot_raw = tot_orb = 0
    for g in gs:
        e = g.number_of_edges()
        r, o = count_aut_orbits_attach(g, max(0, target_e - e), 3)
        tot_raw += r
        tot_orb += o
    print(f"  {label:24s} ({len(gs):3d} parents): raw={tot_raw:6d}, Aut-orbits={tot_orb:6d}")

# Check deg9_sat_edge on the 41 11v QH-closed graphs + 3 survivors!
print("\n=== 11v SC/SCCyc-remaining breakdown ===", flush=True)
c_d9 = c_qh = c_surv = 0
for g in s11_surv:
    e = g.number_of_edges()
    ok_d9, info_d9 = deg9_sat_edge(g)
    ok_qh, amax, _ = qh_25(g)
    if ok_d9:
        c_d9 += 1
    elif ok_qh:
        c_qh += 1
    else:
        c_surv += 1
print(f"  Of {len(s11_surv)} remaining 11v graphs: deg9_sat_edge={c_d9}, remaining qh25={c_qh}, remaining surv={c_surv}")
# Also check specifically which of the 36+5=41 qh25 graphs close by deg9_sat_edge
qh_only = 0; qh_and_d9 = 0
for g in s11_surv:
    ok_d9, _ = deg9_sat_edge(g)
    ok_qh, _, _ = qh_25(g)
    if ok_qh and ok_d9: qh_and_d9 += 1
    elif ok_qh: qh_only += 1
print(f"  Among qh25-closed: also deg9_sat_edge={qh_and_d9}, strictly needing qh25={qh_only}")
