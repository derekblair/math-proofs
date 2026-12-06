# Neon gate-0A work, not a proof; native review pending
"""Test first wave of C_in-free, n-monotone rules on all 114 g=0 orbits."""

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
    # c[x][y] = SL lower bound on |N_W(x) cap N_W(y)| for x != y, x !~ y
    c = [[0]*7 for _ in range(7)]
    for x in range(7):
        for y in range(7):
            if x != y and not adj[x][y]:
                c[x][y] = max(0, min(m[x], m[y]) - 2)
    # r[x][y] = lower bound on |N_W(x) cap N_W(y)| using SL + triple pigeonhole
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

# Rule 1: K13P (generalized K4P'):
# u0 adjacent to x, y, z; v not in {u0,x,y,z} non-adj to x, y, z;
# R_x + R_y + R_z > cap[v] (where R_t = c[v][t]);
# need: for whichever pair {i,j} collides and k is the third, we can pick b in R_j - c (max(Ri,Rj)>=2) and a in R_k - {b,c} (Rk>=3).
# Sufficient: min(Rx,Ry,Rz) >= 3 (or more tightly: if only pair {i,j} can collide, need max(Ri,Rj)>=2 and Rk>=3;
# in fact if ANY two of Rx,Ry,Rz >= 3 and third >= 2? Wait: if Rk=2, a in Rk-{b,c} might be empty! So need all 3 >= 3 if all 3 pairs possible).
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

# Rule 2: P4P (generalized K4P for any P4 = a-b-c-d in G[U]):
# v non-adj to a,b,c,d;
# Any subset of {a,b,c,d} with sum(R_t) > cap[v] forces a collision w in R_i cap R_j;
# Check all 6 pairs {i,j} that can collide:
# (a,b): p in Ra-{w}, q in Rd-{w,p} -> needs Ra>=2, Rd>=3 (or sym Rd>=2, Ra>=3 -> min>=2, max>=3, wait p in Ra, q in Rd, pick p first then q needs Ra>=2, Rd>=3; pick q first then p needs Rd>=2, Ra>=3!)
# (c,d): symmetric -> Ra, Rd
# (b,c): p in Ra-{w}, q in Rd-{w,p} -> needs (Ra>=2,Rd>=3) or (Rd>=2,Ra>=3)
# (a,c): p in Rb-{w}, q in Rd-{w,p} -> needs (Rb>=2,Rd>=3) or (Rd>=2,Rb>=3)
# (b,d): p in Ra-{w}, q in Rc-{w,p} -> needs (Ra>=2,Rc>=3) or (Rc>=2,Ra>=3)
# (a,d): p in Rb-{w}, q in Rc-{w,p} -> needs (Rb>=2,Rc>=3) or (Rc>=2,Rb>=3)
# Wait: in (a,b), w IS in Ra, so Ra-{w} has size Ra-1, so need Ra>=2, Rd>=3 (or wait: w might ALSO be in Rd! So Rd-{w,p} has size >= Rd-2, need Rd>=3!).
# Sufficient for ALL 6 pairs: all four Ra,Rb,Rc,Rd >= 3! (Wait: even if one of them is 2 and the other three >= 3, wait for (a,b) we only need Ra>=2 and Rd>=3 or Rd>=2 and Ra>=3! Let's check exact!)
def rule_P4P(o, adj, c, r):
    cap = o["cap"]
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for a, b, c_, d in itertools.permutations(cand, 4):
            if a > d: continue # symmetry
            if not (adj[a][b] and adj[b][c_] and adj[c_][d]): continue
            Ra, Rb, Rc, Rd = c[v][a], c[v][b], c[v][c_], c[v][d]
            if Ra + Rb + Rc + Rd <= cap[v]: continue
            # Check every pair (i,j) that could have R_i cap R_j != empty (actually all 6 if we just use sum > cap[v])
            # For each pair (i,j), check whether the two endpoint sets (E1, E2) satisfy min>=2 and max>=3
            # (a,b)->(a,d), (c,d)->(a,d), (b,c)->(a,d), (a,c)->(b,d), (b,d)->(a,c), (a,d)->(b,c)
            pairs_ok = (
                (min(Ra, Rd) >= 2 and max(Ra, Rd) >= 3) and
                (min(Rb, Rd) >= 2 and max(Rb, Rd) >= 3) and
                (min(Ra, Rc) >= 2 and max(Ra, Rc) >= 3) and
                (min(Rb, Rc) >= 2 and max(Rb, Rc) >= 3)
            )
            if pairs_ok:
                return ("P4P", v, (a, b, c_, d))
    return None

# Rule 3: P3W (generalized Class 5: NO edges among {x,y,z} needed!):
# v non-adj to x, y, z;
# Inside N_W(v) (size <= cap[v]), R_x, R_y, R_z >= 3, at most one == 3 (so for any i,k, min>=3, max>=4);
# AND R_x + R_y > cap[v], R_x + R_z > cap[v], R_y + R_z > cap[v], AND R_x + R_y + R_z >= cap[v] + 3!
# Wait: we can even relax! We only need: CANNOT avoid distinct c in Ri cap Rj, d in Rj cap Rk (i,j,k distinct).
# Avoiding it means either:
# (i) x123 = 1 and x12=x13=x23=0 => sum(R) <= cap[v] + 2;
# (ii) x123 = 0 and at most one pair overlaps => max(Ri, Rj) + Rk <= cap[v] for some (i,j,k), i.e., some pair has Ri + Rk <= cap[v] AND Rj + Rk <= cap[v]!
# Wait: that means if AT LEAST TWO of the 3 pairs have sum > cap[v]?!
# CHECK THAT!!
# If x123 = 0 and ONLY ONE pair (say {x,y}) overlaps, then x13 = 0 and x23 = 0, so R_z is disjoint from R_x and R_y!
# Wait: R_z disjoint from R_x => R_z + R_x <= cap[v], AND R_z disjoint from R_y => R_z + R_y <= cap[v]!
# That means BOTH (x,z) and (y,z) have sum <= cap[v]!
# So if AT LEAST TWO pairs (say (x,y) and (y,z)) have sum > cap[v], then:
#   - if x123 = 0, we can't have x12 = 0 (since Rx+Ry > cap) AND can't have x23 = 0 (since Ry+Rz > cap), so BOTH x12 >= 1 and x23 >= 1 -> pick c in R_x cap R_y, d in R_y cap R_z (disjoint since x123=0)!
#   - if x123 = 1 and x12=x13=x23=0, sum <= cap + 2 (ruled out by Rx+Ry+Rz >= cap + 3)!
#   - if x123 = 1 and some x_ij >= 1 (say x12>=1), pick c in x123 (lies in R_y cap R_z) and d in x12 (lies in R_x cap R_y)!
#   - if x123 >= 2, pick distinct c, d in x123!
# WAIT A SECOND! If only TWO pairs have sum > cap (say (x,y) and (y,z)), then in the x123=0 case we get j = y,
# while in the x123=1 + x13>=1 case we could get j = x or z! So to cover ALL permutations (i,j,k), we need min(Rx,Ry,Rz)>=3 and at most one == 3!
def rule_P3W(o, adj, c, r):
    cap = o["cap"]
    for v in range(7):
        cand = [t for t in range(7) if t != v and not adj[v][t]]
        for x, y, z in itertools.combinations(cand, 3):
            Rs = sorted([c[v][x], c[v][y], c[v][z]])
            if Rs[0] >= 3 and Rs[1] >= 4 and sum(Rs) >= cap[v] + 3:
                # Need at least 2 of the 3 pairs > cap[v], i.e. Rs[0] + Rs[2] > cap[v] (then Rs[1]+Rs[2] > cap[v] too!)
                if Rs[0] + Rs[2] > cap[v]:
                    return ("P3W", v, (x, y, z))
    return None

# Rule 4: P5_Pair (and U-W paths version!):
# Wait: compute all U-W paths between every pair (x, y) avoiding a forbidden U-set `forbU`, of exact length L (vertices),
# returning the max slack `s` such that connectors can be chosen avoiding ANY s outside vertices!
def best_uw_path(x, y, L, forbU_mask, adj, r):
    # Path x = u0 - ... - uk = y using G[U] edges ('e') or W-connectors ('c'), total vertices = (k+1) + (#c) == L
    # Returns max slack s >= 0 (or -1 if impossible)
    best = -1
    # DFS over U-vertices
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
            # Edge step: +1 vertex
            if adj[cur][nxt] and tot_v + 1 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 1, c_bounds)
            # Connector step: +2 vertices (nxt + connector)
            if r[cur][nxt] > 0 and tot_v + 2 <= L:
                dfs(nxt, u_mask | (1 << nxt), tot_v + 2, c_bounds + [r[cur][nxt]])
    dfs(x, (1 << x), 1, [])
    return best

# Rule 4a: P5_Pair:
# v non-adj x, y; m[v]>=3, m[x]>=3, m[y]>=3;
# Alpha (distinct a in CN(v,x), b in CN(v,y)): needs P5(x,y) avoiding {v} with slack >= 2!
# Beta (CN(v,x) = CN(v,y) = {z}): pick w in Xv-{z}, a in Xx-{z}, b in Xy-{z,a}; needs P5(x,y) avoiding {v} with slack >= 3!
# (OR pick connectors first avoiding nothing? Wait: if P5 has k connectors, pick them first, then need mv >= 2+k, mx >= 2+k, my >= 3+k!)
def rule_P5_Pair(o, adj, c, r):
    m = o["m"]
    for v in range(7):
        if m[v] < 3: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 3]
        for x, y in itertools.combinations(cand, 2):
            s = best_uw_path(x, y, 5, 1 << v, adj, r)
            if s >= 3:
                return ("P5_Pair", v, (x, y), s)
            # Also check picking k=1 connector first: needs s>=0 (i.e., r>=1), mv>=3, mx>=3, my>=4 (or mx>=4, my>=3)
            # Wait: in Alpha we ALSO need P5 with slack >= 2 to avoid {a, b}!
            if s >= 2 and (max(m[x], m[y]) >= 4):
                # Check if best_uw_path used <= 1 connector: if s>=2 and only 1 connector, r>=3 so alpha (slack 2) works AND beta (pick c first, then w in Xv-{z,c}, a in Xx-{z,c}, b in Xy-{z,c,a}) works!
                # Wait: even with 2 connectors, if s>=2 then alpha works, and in beta pick c1,c2 first -> need mv>=4, min(mx,my)>=4, max(mx,my)>=5.
                # Let's check exact connector count!
                pass
    return None

# Rule 4b: P4_Edge:
# v1 ~ v2, x ~ y (disjoint); v1 !~ x, v2 !~ y;
# m[v1]>=3, m[v2]>=3, m[x]>=3, m[y]>=3, and either (m[x]>=4 or m[y]>=4 or m[v1]>=4 or m[v2]>=4);
# Alpha (distinct a in CN(v1,x), b in CN(v2,y)): needs P4(x,y) avoiding {v1, v2} with slack >= 2!
# Beta (CN(v1,x) = CN(v2,y) = {z}): v1-w1-a-x-y-b-w2-v2-v1 uses NO connectors!
# Check exact m bounds for Beta:
# Pick w1 in X[v1]-{z} (needs m[v1]>=2); w2 in X[v2]-{z, w1} (needs m[v2]>=3);
# a in X[x]-{z, w2} (a!=w1 auto; needs m[x]>=3); b in X[y]-{z, w1, a} (b!=w2 auto; needs m[y]>=4)!
# By symmetry between (v1,x) and (v2,y), and between (v1,v2) and (x,y): just need min>=3 (for SL) and max(m[v1],m[v2],m[x],m[y]) >= 4!
# Wait: check if max = m[v2] >= 4 works! Pick a in Xx-{z} (>=2), b in Xy-{z,a} (>=3), w1 in Xv1-{z,b} (>=3, w1!=a auto), w2 in Xv2-{z,a,w1} (>=4, w2!=b auto)! YES!!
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

# Rule 5: Generalized Class 1 (edge v1-v2 + triple {x,y,z} non-adj to v1,v2):
# Wait: if v1~v2, {x,y,z} disjoint from {v1,v2}, v1 !~ x,z and v2 !~ y (Wait: we need CN(v1,x)=CN(v2,y)=CN(v1,z)={z0}!)
# To force CN(v1,x) = CN(v2,y) and CN(v1,z) = CN(v2,y):
#   need P4(x, y) avoiding {v1, v2} (slack >= 2) AND P4(z, y) avoiding {v1, v2} (slack >= 2)!
# Then if all three CN's are non-empty (m[v1],m[v2],m[x],m[y],m[z] >= 3), either Alpha closes C8,
# OR CN(v1, x) = CN(v1, z) = {z0}!
# And then w in X[v1]-{z0} sees ALL of X[x]-{z0} and X[z]-{z0}, so ANY P5(x, z) avoiding {v1} (slack >= 3, or k=1 connector with max(mx,mz)>=4 and mv1>=3 and min(mx,mz)>=3) closes C8!!
def rule_Class1_Gen(o, adj, c, r):
    m = o["m"]
    for v1, v2 in o["GU_edges"]:
        for u1, u2 in ((v1, v2), (v2, v1)):
            if m[u1] < 3 or m[u2] < 3: continue
            rem = [t for t in range(7) if t not in (u1, u2) and m[t] >= 3]
            for y in rem:
                if adj[u2][y]: continue
                cand_xz = [t for t in rem if t != y and not adj[u1][t]]
                for x, z in itertools.combinations(cand_xz, 2):
                    if best_uw_path(x, y, 4, (1<<u1)|(1<<u2), adj, r) < 2: continue
                    if best_uw_path(z, y, 4, (1<<u1)|(1<<u2), adj, r) < 2: continue
                    # Now Beta has CN(u1,x) = CN(u1,z) = {z0}
                    # Need P5(x, z) avoiding {u1} with slack >= 3, OR with 1 connector (r>=1) and m[u1]>=3, min(mx,mz)>=3, max(mx,mz)>=4
                    s5 = best_uw_path(x, z, 5, 1<<u1, adj, r)
                    if s5 >= 3:
                        return ("Class1_Gen", (u1, u2), (x, y, z), s5)
                    # Check 1-connector P5(x,z) avoiding u1:
                    if max(m[x], m[z]) >= 4:
                        # 1 connector means 4 U-vertices: x, a, b, z (3 steps: 2 edges, 1 connector)
                        for a, b in itertools.permutations([t for t in range(7) if t not in (u1, x, z)], 2):
                            # x-a-b-z with one connector and two edges
                            if (r[x][a] >= 1 and adj[a][b] and adj[b][z]) or \
                               (adj[x][a] and r[a][b] >= 1 and adj[b][z]) or \
                               (adj[x][a] and adj[a][b] and r[b][z] >= 1):
                                return ("Class1_Gen_1c", (u1, u2), (x, y, z))
    return None

# Wait: also check P5_Pair with 1 connector in Beta!
def rule_P5_Pair_1c(o, adj, c, r):
    m = o["m"]
    for v in range(7):
        if m[v] < 3: continue
        cand = [t for t in range(7) if t != v and not adj[v][t] and m[t] >= 3]
        for x, y in itertools.combinations(cand, 2):
            if max(m[x], m[y]) < 4: continue
            # Need Alpha: P5(x,y) avoiding v with slack >= 2
            if best_uw_path(x, y, 5, 1<<v, adj, r) < 2: continue
            # Beta: 1-connector P5(x,y) avoiding v with r >= 1
            for a, b in itertools.permutations([t for t in range(7) if t not in (v, x, y)], 2):
                if (r[x][a] >= 1 and adj[a][b] and adj[b][y]) or \
                   (adj[x][a] and r[a][b] >= 1 and adj[b][y]) or \
                   (adj[x][a] and adj[a][b] and r[b][y] >= 1):
                    return ("P5_Pair_1c", v, (x, y))
    return None

rules = [
    ("K13P", rule_K13P),
    ("P4P", rule_P4P),
    ("P3W", rule_P3W),
    ("P5_Pair", rule_P5_Pair),
    ("P5_Pair_1c", rule_P5_Pair_1c),
    ("P4_Edge", rule_P4_Edge),
    ("Class1_Gen", rule_Class1_Gen),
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
