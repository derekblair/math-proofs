# Neon gate-0A work, not a proof; native review pending
"""Test rules on all 141 Delta=9 orbits AND all 13 Delta=10 residues (bad13.json)."""

import json
import itertools
import collections

def get_adj(GU_edges):
    adj = [[False]*7 for _ in range(7)]
    for a, b in GU_edges:
        adj[a][b] = adj[b][a] = True
    return adj

def sl_bounds(m, cap, adj):
    c = [[0]*7 for _ in range(7)]
    for x in range(7):
        for y in range(7):
            if x != y and not adj[x][y]:
                c[x][y] = max(0, min(m[x], m[y]) - 2)
    r = [[0]*7 for _ in range(7)]
    for x in range(7):
        for y in range(7):
            if x == y: continue
            best = c[x][y]
            for v in range(7):
                if v in (x, y): continue
                if not adj[v][x] and not adj[v][y]:
                    best = max(best, c[v][x] + c[v][y] - cap[v])
            r[x][y] = best
    return c, r

def best_uw_path_with_witness(x, y, L, forbU_mask, adj, r):
    best = -1
    best_path = None
    def dfs(cur, u_mask, tot_v, steps, c_bounds):
        nonlocal best, best_path
        if cur == y:
            if tot_v == L:
                if not c_bounds:
                    s = 99
                else:
                    sb = sorted(c_bounds)
                    s = min(sb[i] - (i + 1) for i in range(len(sb)))
                if s > best:
                    best = s
                    best_path = list(steps)
            return
        if tot_v >= L:
            return
        for nxt in range(7):
            if (u_mask >> nxt) & 1: continue
            if (forbU_mask >> nxt) & 1: continue
            if adj[cur][nxt] and tot_v + 1 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 1, steps + [('e', cur, nxt)], c_bounds)
            if r[cur][nxt] > 0 and tot_v + 2 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 2, steps + [('c', cur, nxt, r[cur][nxt])], c_bounds + [r[cur][nxt]])
    dfs(x, (1 << x), 1, [], [])
    return best, best_path

def rule_K13P(m, cap, adj, c, r):
    for v in range(7):
        for u0 in range(7):
            if u0 == v: continue
            nbrs = [t for t in range(7) if t != v and adj[u0][t] and not adj[v][t]]
            for x, y, z in itertools.combinations(nbrs, 3):
                Rx, Ry, Rz = c[v][x], c[v][y], c[v][z]
                if min(Rx, Ry, Rz) >= 3 and Rx + Ry + Rz > cap[v]:
                    return {"rule": "K13P", "v": v, "u0": u0, "leaves": [x, y, z], "R": [Rx, Ry, Rz], "cap_v": cap[v]}
    return None

def rule_P4P(m, cap, adj, c, r):
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for a, b, c_, d in itertools.permutations(cand, 4):
            if a > d: continue
            if not (adj[a][b] and adj[b][c_] and adj[c_][d]): continue
            Ra, Rb, Rc, Rd = c[v][a], c[v][b], c[v][c_], c[v][d]
            if Ra + Rb + Rc + Rd <= cap[v]: continue
            pairs_ok = (
                (min(Ra, Rd) >= 2 and max(Ra, Rd) >= 3) and
                (min(Rb, Rd) >= 2 and max(Rb, Rd) >= 3) and
                (min(Ra, Rc) >= 2 and max(Ra, Rc) >= 3) and
                (min(Rb, Rc) >= 2 and max(Rb, Rc) >= 3)
            )
            if pairs_ok:
                return {"rule": "P4P", "v": v, "P4": [a, b, c_, d], "R": [Ra, Rb, Rc, Rd], "cap_v": cap[v]}
    return None

def rule_P3W(m, cap, adj, c, r):
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for x, y, z in itertools.combinations(cand, 3):
            Rs = sorted([c[v][x], c[v][y], c[v][z]])
            if Rs[0] >= 3 and Rs[1] >= 4 and sum(Rs) >= cap[v] + 3 and Rs[0] + Rs[2] > cap[v]:
                return {"rule": "P3W", "v": v, "triple": [x, y, z], "R": [c[v][x], c[v][y], c[v][z]], "cap_v": cap[v]}
    return None

def rule_P5_Pair(m, cap, adj, c, r):
    for v in range(7):
        if m[v] < 3: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 3]
        for x, y in itertools.combinations(cand, 2):
            s, path5 = best_uw_path_with_witness(x, y, 5, 1 << v, adj, r)
            if s >= 3:
                return {"rule": "P5_Pair", "v": v, "pair": [x, y], "slack5": s, "P5": path5}
    return None

def rule_P5P4_Pair(m, cap, adj, c, r):
    for v in range(7):
        if m[v] < 2: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 2]
        for x, y in itertools.combinations(cand, 2):
            if max(m[x], m[y]) < 3: continue
            s5, path5 = best_uw_path_with_witness(x, y, 5, 1 << v, adj, r)
            if s5 < 3: continue
            s4, path4 = best_uw_path_with_witness(x, y, 4, 1 << v, adj, r)
            if s4 >= 3:
                return {"rule": "P5P4_Pair", "v": v, "pair": [x, y], "slack5": s5, "P5": path5, "slack4": s4, "P4": path4}
    return None

def rule_P4_Edge(m, cap, adj, c, r):
    GU_edges = [(i, j) for i in range(7) for j in range(i+1, 7) if adj[i][j]]
    for v1, v2 in GU_edges:
        if m[v1] < 3 or m[v2] < 3: continue
        for x, y in GU_edges:
            if x in (v1, v2) or y in (v1, v2): continue
            if m[x] < 3 or m[y] < 3: continue
            if max(m[v1], m[v2], m[x], m[y]) < 4: continue
            for (a1, a2) in ((x, y), (y, x)):
                if not adj[v1][a1] and not adj[v2][a2]:
                    s, path4 = best_uw_path_with_witness(a1, a2, 4, (1 << v1) | (1 << v2), adj, r)
                    if s >= 2:
                        return {"rule": "P4_Edge", "e1": [v1, v2], "e2": [a1, a2], "slack4": s, "P4": path4}
    return None

RULES = [
    ("K13P", rule_K13P),
    ("P4P", rule_P4P),
    ("P3W", rule_P3W),
    ("P5_Pair", rule_P5_Pair),
    ("P5P4_Pair", rule_P5P4_Pair),
    ("P4_Edge", rule_P4_Edge),
]

def solve(GU_edges, m, cap):
    adj = get_adj(GU_edges)
    c, r = sl_bounds(m, cap, adj)
    for name, fn in RULES:
        w = fn(m, cap, adj, c, r)
        if w is not None:
            return w
    return None

# 1. All 141 Delta=9 orbits
with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

cnt_all = collections.Counter()
cnt_by_g = collections.defaultdict(collections.Counter)
open_d9 = []
for idx, o in enumerate(orbits):
    w = solve(o["GU_edges"], o["m"], o["cap"])
    if w is None:
        open_d9.append((idx, o))
    else:
        cnt_all[w["rule"]] += 1
        cnt_by_g[o["g"]][w["rule"]] += 1

print(f"=== Delta = 9 (141 orbits) ===")
print(f"Closed: {len(orbits) - len(open_d9)}/{len(orbits)}, Open: {len(open_d9)}")
print("Overall breakdown:", dict(cnt_all))
for g in sorted(cnt_by_g):
    print(f"  g={g}: total={sum(cnt_by_g[g].values())} {dict(cnt_by_g[g])}")

# Also check if P4_Edge is even needed, or what happens on the 1 orbit P4_Edge hit!
print("\nChecking which orbit(s) needed P4_Edge:")
for idx, o in enumerate(orbits):
    adj = get_adj(o["GU_edges"])
    c, r = sl_bounds(o["m"], o["cap"], adj)
    others = [name for name, fn in RULES if name != "P4_Edge" and fn(o["m"], o["cap"], adj, c, r) is not None]
    if not others:
        w = rule_P4_Edge(o["m"], o["cap"], adj, c, r)
        print(f"  orbit #{idx} g={o['g']} F={o['F_id']} m={o['m']} cap={o['cap']} -> {w}")

# 2. Delta = 10 calibration (bad13.json)
print("\n=== Delta = 10 calibration (13 residues in bad13.json) ===")
with open("/workspace/research/STRC6/k4d10/search/bad13.json") as f:
    B13 = json.load(f)
K7 = set(itertools.combinations(range(7), 2))
open_d10 = []
for i, (F, m) in enumerate(B13):
    Fs = {tuple(sorted(e)) for e in F}
    GU = sorted(K7 - Fs)
    deg = [sum(1 for e in GU if x in e) for x in range(7)]
    cap = [10 - d for d in deg]
    w = solve(GU, m, cap)
    print(f"  d10 vec #{i:2d}: m={m} cap={cap} -> {w['rule'] if w else 'OPEN'} {w if w else ''}")
    if w is None:
        open_d10.append(i)
print(f"Delta = 10 closed: {len(B13) - len(open_d10)}/{len(B13)}, open: {open_d10}")
