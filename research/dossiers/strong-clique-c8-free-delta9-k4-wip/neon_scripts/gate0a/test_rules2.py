# Neon gate-0A work, not a proof; native review pending
"""Test wave-2 C_in-free, n-monotone rules (including m_v >= 2 P5P4_Pair and Class1_m2) on all 114 g=0 orbits."""

import json
import itertools
import collections

with open("/workspace/research/STRC6/k4d9/exp05/orbits141.json") as f:
    orbits = json.load(f)

g0 = [o for o in orbits if o["g"] == 0]

def get_adj(o):
    GU = {tuple(sorted(e)) for e in o["GU_edges"]}
    adj = [[False]*7 for _ in range(7)]
    for a, b in GU:
        adj[a][b] = adj[b][a] = True
    return adj

def sl_bounds(o, adj):
    m, cap = o["m"], o["cap"]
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

def best_uw_path(x, y, L, forbU_mask, adj, r):
    best = -1
    def dfs(cur, u_mask, tot_v, c_bounds):
        nonlocal best
        if cur == y:
            if tot_v == L:
                if not c_bounds:
                    best = 99
                else:
                    sb = sorted(c_bounds)
                    s = min(sb[i] - (i + 1) for i in range(len(sb)))
                    if s > best: best = s
            return
        if tot_v >= L:
            return
        for nxt in range(7):
            if (u_mask >> nxt) & 1: continue
            if (forbU_mask >> nxt) & 1: continue
            if adj[cur][nxt] and tot_v + 1 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 1, c_bounds)
            if r[cur][nxt] > 0 and tot_v + 2 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 2, c_bounds + [r[cur][nxt]])
    dfs(x, (1 << x), 1, [])
    return best

def rule_K13P(o, adj, c, r):
    cap = o["cap"]
    for v in range(7):
        for u0 in range(7):
            if u0 == v: continue
            nbrs = [t for t in range(7) if t != v and adj[u0][t] and not adj[v][t]]
            for x, y, z in itertools.combinations(nbrs, 3):
                Rx, Ry, Rz = c[v][x], c[v][y], c[v][z]
                if min(Rx, Ry, Rz) >= 3 and Rx + Ry + Rz > cap[v]:
                    return ("K13P", v, u0, (x, y, z))
    return None

def rule_P4P(o, adj, c, r):
    cap = o["cap"]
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
                return ("P4P", v, (a, b, c_, d))
    return None

def rule_P3W(o, adj, c, r):
    cap = o["cap"]
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for x, y, z in itertools.combinations(cand, 3):
            Rs = sorted([c[v][x], c[v][y], c[v][z]])
            if Rs[0] >= 3 and Rs[1] >= 4 and sum(Rs) >= cap[v] + 3 and Rs[0] + Rs[2] > cap[v]:
                return ("P3W", v, (x, y, z))
    return None

def rule_P5_Pair(o, adj, c, r):
    m = o["m"]
    for v in range(7):
        if m[v] < 3: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 3]
        for x, y in itertools.combinations(cand, 2):
            s = best_uw_path(x, y, 5, 1 << v, adj, r)
            if s >= 3:
                return ("P5_Pair", v, (x, y), s)
    return None

# NEW: P5P4_Pair (m_v >= 2, no SL needed between v and x,y!)
def rule_P5P4_Pair(o, adj, c, r):
    m = o["m"]
    for v in range(7):
        if m[v] < 2: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 2]
        for x, y in itertools.combinations(cand, 2):
            if max(m[x], m[y]) < 3: continue
            s5 = best_uw_path(x, y, 5, 1 << v, adj, r)
            if s5 < 3: continue
            s4 = best_uw_path(x, y, 4, 1 << v, adj, r)
            if s4 >= 3:
                return ("P5P4_Pair", v, (x, y), s5, s4)
    return None

def rule_P4_Edge(o, adj, c, r):
    m = o["m"]
    for v1, v2 in o["GU_edges"]:
        if m[v1] < 3 or m[v2] < 3: continue
        for x, y in o["GU_edges"]:
            if x in (v1, v2) or y in (v1, v2): continue
            if m[x] < 3 or m[y] < 3: continue
            if max(m[v1], m[v2], m[x], m[y]) < 4: continue
            for (a1, a2) in ((x, y), (y, x)):
                if not adj[v1][a1] and not adj[v2][a2]:
                    s = best_uw_path(a1, a2, 4, (1 << v1) | (1 << v2), adj, r)
                    if s >= 2:
                        return ("P4_Edge", (v1, v2), (a1, a2), s)
    return None

# NEW: Class1_m2 (works even when m[v1], m[v2] >= 2!)
# Suppose u1 ~ u2 in G[U], and {x, y, z} disjoint from {u1, u2} with u1, u2 non-adj to {x, y, z},
# m[u1] >= 2, m[u2] >= 2, m[x], m[y], m[z] >= 3;
# AND for every ordered pair (a, b) of distinct elements of {x, y, z}:
#   best_uw_path(a, b, 4, (1<<u1)|(1<<u2), adj, r) >= 2 (so Alpha kills any distinct w in CN(u1,a), d in CN(u2,b)),
# AND for every unordered pair {a, b} of {x, y, z}:
#   best_uw_path(a, b, 5, (1<<u1)|(1<<u2), adj, r) >= 3! (Actually avoiding just u1 or u2 suffices!)
# Check ALL cases when Alpha fails:
#   Case A: at least 2 of CN(u2, x), CN(u2, y), CN(u2, z) are empty (say CN(u2, a) = CN(u2, b) = empty):
#     pick ANY w in X[u2] (m[u2]>=1), a' in X[a] (m[a]>=1), b' in X[b]-{a'} (m[b]>=2):
#     w ~ a', w ~ b', and P5(a, b) avoiding u2 (slack >= 3) gives w - a' - a - P5(a,b) - b - b' - w = C8!
#   Case B: at least 2 of CN(u2, x), CN(u2, y), CN(u2, z) are non-empty (say CN(u2, p) != empty and CN(u2, q) != empty):
#     - If there exist distinct d1 in CN(u2, p) and d2 in CN(u2, q), then for EVERY a in {x, y, z},
#       pick whichever of p, q differs from a -> CN(u1, a) must be empty! (If w in CN(u1, a), w differs from at least one of d1, d2 -> Alpha!)
#       Wait: if a == p, we use q (d2); if CN(u1, p) has w != d2 -> Alpha, so CN(u1, p) <= {d2}!
#       Wait carefully! If d1 != d2, CN(u1, r) (r != p, q) cannot contain ANY vertex (neither d1 nor d2 works because w!=d1 or w!=d2 -> Alpha!), so CN(u1, r) = empty!
#       And CN(u1, p) <= {d2}, CN(u1, q) <= {d1}.
#       HOLD ON! Can CN(u1, p) = {d2} and CN(u1, q) = {d1} with d1 != d2?
#       Wait: in that case, CN(u1, r) = empty AND CN(u1, p) <= {d2}!
#       So for the pair (r, p), CN(u1, r) union CN(u1, p) <= {d2} (size <= 1)!!
#       Therefore picking w in X[u1] - {d2} (exists since m[u1] >= 2!) gives w !~ r AND w !~ p,
#       and every a' in X[r] (since CN(u1, r)=empty, a' !~ u1) and b' in X[p]-{d2, a'} (m[p]>=3) gives w ~ a', w ~ b',
#       closing C8 via P5(r, p)!!
#     - Otherwise ALL nonempty CN(u2, t) equal the SAME singleton {z0} (say CN(u2, p) = CN(u2, q) = {z0}):
#       Then for EVERY a in {x, y, z}, whichever of p, q != a forces CN(u1, a) <= {z0}!
#       Pick w in X[u1] - {z0} (m[u1] >= 2): w !~ x, y, z, pick a' in X[x]-{z0}, b' in X[y]-{z0, a'} -> C8 via P5(x, y)!!
#   WHOA!! THAT COVERS 100% OF CASES!! Even with m[u1], m[u2] >= 2!!
def rule_Class1_m2(o, adj, c, r):
    m = o["m"]
    for v1, v2 in o["GU_edges"]:
        if m[v1] < 2 or m[v2] < 2: continue
        rem = [t for t in range(7) if t not in (v1, v2) and m[t] >= 3 and not adj[v1][t] and not adj[v2][t]]
        for x, y, z in itertools.combinations(rem, 3):
            ok4 = True
            for a, b in itertools.combinations((x, y, z), 2):
                if best_uw_path(a, b, 4, (1<<v1)|(1<<v2), adj, r) < 2:
                    ok4 = False; break
            if not ok4: continue
            ok5 = True
            for a, b in itertools.combinations((x, y, z), 2):
                if best_uw_path(a, b, 5, 1<<v1, adj, r) < 3 or best_uw_path(a, b, 5, 1<<v2, adj, r) < 3:
                    ok5 = False; break
            if ok5:
                return ("Class1_m2", (v1, v2), (x, y, z))
    return None

rules = [
    ("K13P", rule_K13P),
    ("P4P", rule_P4P),
    ("P3W", rule_P3W),
    ("P5_Pair", rule_P5_Pair),
    ("P5P4_Pair", rule_P5P4_Pair),
    ("P4_Edge", rule_P4_Edge),
    ("Class1_m2", rule_Class1_m2),
]

closed_by = collections.Counter()
still_open = []
for idx, o in enumerate(g0):
    adj = get_adj(o)
    c, r = sl_bounds(o, adj)
    hit = None
    for name, fn in rules:
        res = fn(o, adj, c, r)
        if res is not None:
            hit = name
            break
    if hit:
        closed_by[hit] += 1
    else:
        still_open.append((idx, o))

print(f"Closed {len(g0) - len(still_open)}/{len(g0)} g=0 orbits! Still open: {len(still_open)}")
print("Breakdown:", dict(closed_by))
print("\nStill open orbits:")
for idx, o in still_open:
    print(f"  #{idx:3d} F={o['F_id']:4d} eGU={o['eGU']:2d} m={o['m']} cap={o['cap']} edges={o['GU_edges']}")
