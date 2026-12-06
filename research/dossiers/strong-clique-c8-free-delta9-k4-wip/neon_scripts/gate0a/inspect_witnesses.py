# Neon gate-0A work, not a proof; native review pending
"""Inspect exact witnesses on all 141 orbits, plus check ext7-only (540 vecs) and w70d-only (791 vecs)."""

import json
import itertools
import collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

from check_all141_and_d10 import get_adj, sl_bounds, solve, RULES

with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

print("=== Detailed witness statistics on all 141 orbits ===")
conn_counts = collections.Counter()
p5p4_list = []
for idx, o in enumerate(orbits):
    w = solve(o["GU_edges"], o["m"], o["cap"])
    assert w is not None
    if w["rule"] in ("P5_Pair", "P5P4_Pair", "P4_Edge"):
        if "P5" in w:
            k5 = sum(1 for st in w["P5"] if st[0] == 'c')
            conn_counts[(w["rule"], "P5", k5)] += 1
        if "P4" in w:
            k4 = sum(1 for st in w["P4"] if st[0] == 'c')
            conn_counts[(w["rule"], "P4", k4)] += 1
    if w["rule"] == "P5P4_Pair":
        p5p4_list.append((idx, o, w))

print("Connector counts in path witnesses:", dict(conn_counts))
print(f"\nAll {len(p5p4_list)} orbits using P5P4_Pair:")
for idx, o, w in p5p4_list:
    print(f"  #{idx:3d} g={o['g']} F={o['F_id']:4d} m={o['m']} cap={o['cap']} -> v={w['v']} pair={w['pair']} P5={w['P5']} (s={w['slack5']}) P4={w['P4']} (s={w['slack4']})")

# Also check: how many of the 114 g=0 orbits are closed by EACH individual rule?
print("\nIndividual rule coverage on 114 g=0 orbits (and 141 all):")
g0 = [o for o in orbits if o["g"] == 0]
for name, fn in RULES:
    h0 = 0
    ha = 0
    for o in orbits:
        adj = get_adj(o["GU_edges"])
        c, r = sl_bounds(o["m"], o["cap"], adj)
        if fn(o["m"], o["cap"], adj, c, r) is not None:
            ha += 1
            if o["g"] == 0:
                h0 += 1
    print(f"  {name:10s}: {h0:3d}/114 (g=0), {ha:3d}/141 (all)")

# Check minimal hitting set of rules!
# Notice P5_Pair and P5P4_Pair: what if we test ONLY {K13P, P3W, P5_Pair, P5P4_Pair, P4_Edge} (5 rules)?
# Already saw P4P was 0 on 141 (because k4p_ok already ran before orbits141.json).
# Let's check what happens on ALL ext7-open vectors at g=0,1,2 (WITHOUT k4p_ok)!
print("\n=== Checking ALL ext7-open orbits (WITHOUT k4p_ok filter) ===")
D = 9
ATLAS7 = [(gi, g) for gi, g in enumerate(graph_atlas_g()) if g.number_of_nodes() == 7]
cyc7 = []
for L in range(3, 8):
    for S in itertools.combinations(range(7), L):
        for p in itertools.permutations(S[1:]):
            if p[0] < p[-1]:
                cc = (S[0],) + p
                cyc7.append((L, tuple((min(cc[i], cc[(i+1)%L]), max(cc[i], cc[(i+1)%L])) for i in range(L))))

def bounds_U(u, F, m, cap):
    cc = {(x,y): max(0, min(m[x], m[y])-2) for x, y in itertools.combinations(range(u), 2) if (x,y) in F}
    rr = {}
    for x, y in itertools.combinations(range(u), 2):
        best = cc.get((x,y), 0)
        for v in range(u):
            if v in (x,y): continue
            k1 = (x,v) if x < v else (v,x); k2 = (y,v) if y < v else (v,y)
            if k1 in cc and k2 in cc: best = max(best, cc[k1]+cc[k2]-cap[v])
        rr[(x,y)] = best
    return rr

def ext7_ok(F, m, cap):
    rr = bounds_U(7, F, m, cap)
    for L, es in cyc7:
        nc = 8 - L
        if nc < 0 or nc > L: continue
        fe = [e for e in es if e in F]; ge = [e for e in es if e not in F]
        ex = nc - len(fe)
        if ex < 0 or ex > len(ge): continue
        rs = sorted([rr[e] for e in fe] + (sorted((rr[e] for e in ge), reverse=True)[:ex] if ex else []))
        if all(rs[i] >= i+1 for i in range(nc)): return True
    return False

tot_ext7_open = 0
closed_ext7 = 0
open_ext7 = []
rule_ext7 = collections.Counter()
for g_def in range(0, 3):
    for gi, g in ATLAS7:
        if g.number_of_edges() == 0: continue
        F = {(min(a,b), max(a,b)) for a, b in g.edges()}
        dF = [g.degree(x) for x in range(7)]
        cap = [min(D, D - 6 + dF[x]) for x in range(7)]
        eGU = 21 - len(F)
        if g_def > eGU: continue
        need = 43 - eGU + g_def
        if sum(cap) < need: continue
        fe_list = sorted({tuple(sorted(e for e in es if e in F)) for L, es in cyc7 if L + sum(1 for e in es if e in F) == 8}, key=len)
        suf = [0]*8
        for i in range(6, -1, -1): suf[i] = suf[i+1] + cap[i]
        cur = [0]*7; vecs = []
        def rec(i, rem):
            if i == 7:
                if rem == 0:
                    for fe in fe_list:
                        if all(sorted(min(cur[a], cur[b]) for a, b in fe)[k] >= k + 3 for k in range(len(fe))): return
                    vecs.append(tuple(cur))
                return
            lo = max(0, rem - suf[i+1]); hi = min(cap[i], rem)
            for v in range(lo, hi+1): cur[i] = v; rec(i+1, rem-v)
        rec(0, need)
        v1 = [m for m in vecs if not ext7_ok(F, m, cap)]
        if not v1: continue
        auts = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
        reps = sorted({min(tuple(m[p[i]] for i in range(7)) for p in auts) for m in v1})
        GU = sorted((a, b) for a, b in itertools.combinations(range(7), 2) if (a, b) not in F)
        for m in reps:
            tot_ext7_open += 1
            w = solve(GU, list(m), cap)
            if w is not None:
                closed_ext7 += 1
                rule_ext7[w["rule"]] += 1
            else:
                open_ext7.append((g_def, gi, list(m), cap))

print(f"All ext7-open orbits (g=0,1,2, NO k4p_ok filter): closed {closed_ext7}/{tot_ext7_open}, open {len(open_ext7)}")
print("Breakdown:", dict(rule_ext7))
if open_ext7:
    print("Open:", open_ext7[:10])
