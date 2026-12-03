# Neon gate-0B work, not a proof; native review pending
"""Explore exact genc8d7 oracles, 11v e=25 survivors, disconnected intermediates,
and cut-split / partition closures for Gate 0B."""

import itertools
import subprocess
import time
from collections import Counter
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

GENC8D7 = "/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7"

def run_genc8d7(n, emin, emax, connected=False, dmax=9):
    cmd = [GENC8D7, "-q", f"-D{dmax}"]
    if connected:
        cmd.append("-c")
    cmd += [str(n), f"{emin}:{emax}"]
    out = subprocess.check_output(cmd, text=True)
    gs = []
    for line in out.splitlines():
        line = line.strip()
        if line:
            gs.append(nx.from_graph6_bytes(line.encode()))
    return gs

def adj_masks(G):
    n = G.number_of_nodes()
    adj = [0] * n
    for u, v in G.edges():
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return n, adj

def path_len_masks(n, adj, max_k=7):
    """Return pl[u][v] bitmask of vertex counts k in 2..max_k of simple paths u..v."""
    pl = [[0] * n for _ in range(n)]
    for s in range(n):
        st = [(s, 1 << s, 1)]
        while st:
            x, mk, d = st.pop()
            if d >= 2:
                pl[s][x] |= 1 << d
            if d == max_k:
                continue
            rem = adj[x] & ~mk
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                st.append((y, mk | lsb, d + 1))
    return pl

def min_vc_ge2_sub(adj, verts):
    """True iff induced subgraph on verts has tau >= 2."""
    vm = 0
    for v in verts:
        vm |= 1 << v
    edges = []
    for i, u in enumerate(verts):
        nb = adj[u] & vm
        for v in verts[i+1:]:
            if (nb >> v) & 1:
                edges.append((u, v))
    if not edges:
        return False
    for v in verts:
        if all(v == a or v == b for a, b in edges):
            return False
    return True

def pair_sc_cut(adj_a, verts_a, adj_b, verts_b):
    """Check if disjoint induced subgraphs on verts_a (in adj_a) and verts_b (in adj_b)
    kill by SC-cut (restricting to non-isolated vertices of each)."""
    def prep(adj, verts):
        vm = 0
        for v in verts:
            vm |= 1 << v
        ni = [v for v in verts if (adj[v] & vm) != 0]
        if len(ni) < 3:
            return None
        if not min_vc_ge2_sub(adj, ni):
            return None
        m = len(ni)
        idx = {v: i for i, v in enumerate(ni)}
        sub_adj = [0] * m
        for i, u in enumerate(ni):
            for j, v in enumerate(ni):
                if (adj[u] >> v) & 1:
                    sub_adj[i] |= 1 << j
        pl = path_len_masks(m, sub_adj, max_k=6)
        return m, pl
    pa = prep(adj_a, verts_a)
    if pa is None:
        return False
    pb = prep(adj_b, verts_b)
    if pb is None:
        return False
    mA, plA = pa
    mB, plB = pb
    for a1 in range(mA):
        for a2 in range(a1 + 1, mA):
            ma = plA[a1][a2]
            needB = 0
            for k in range(2, 7):
                if (ma >> k) & 1:
                    needB |= 1 << (8 - k)
            for b1 in range(mB):
                for b2 in range(b1 + 1, mB):
                    if not (plB[b1][b2] & needB):
                        return False
    return True

def graph_sc_cut(G):
    """Check SC-cut on cut-vertex splits AND disconnected splits of G (plus 2-core)."""
    n, adj = adj_masks(G)
    # 1. Disconnected split
    comps = list(nx.connected_components(G))
    if len(comps) >= 2:
        comps.sort(key=len, reverse=True)
        for i in range(len(comps)):
            A = sorted(comps[i])
            B = sorted(v for j, c in enumerate(comps) if j != i for v in c)
            if pair_sc_cut(adj, A, adj, B):
                return ("disc", A, B)
    # 2. Cut-vertex splits
    for s in nx.articulation_points(G):
        H = G.copy()
        H.remove_node(s)
        cs = sorted(nx.connected_components(H), key=len, reverse=True)
        if len(cs) >= 2:
            # try largest vs rest, and also all bipartitions if >2 comps
            A = sorted(cs[0])
            B = sorted(v for c in cs[1:] for v in c)
            if pair_sc_cut(adj, A, adj, B):
                return ("cut", s, A, B)
            # try 2-core of A and B too
            def two_core_verts(vs):
                vs = set(vs)
                while True:
                    rem = [v for v in vs if sum(1 for u in vs if (adj[v] >> u) & 1) < 2]
                    if not rem:
                        break
                    for v in rem:
                        vs.remove(v)
                return sorted(vs)
            A2 = two_core_verts(A)
            B2 = two_core_verts(B)
            if A2 and B2 and pair_sc_cut(adj, A2, adj, B2):
                return ("cut_2core", s, A2, B2)
    return None

def qh_25(G):
    n, adj = adj_masks(G)
    e = G.number_of_edges()
    pl = path_len_masks(n, adj, max_k=7)
    p7 = [0] * n
    p6 = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j:
                if (pl[i][j] >> 7) & 1:
                    p7[i] |= 1 << j
                if (pl[i][j] >> 6) & 1:
                    p6[i] |= 1 << j
    free = []
    def ef(v, cur, blk):
        free.append(cur)
        for u in range(v, n):
            if not ((blk >> u) & 1):
                ef(u + 1, cur | (1 << u), blk | p7[u])
    ef(0, 0, 0)
    amax = max(x.bit_count() for x in free)
    min_need = 43 - (0 if e <= 25 else 1) - e
    if 2 * amax >= min_need:
        return False, amax, None
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp:
            lsb = tmp & -tmp
            nb |= p6[lsb.bit_length() - 1]
            tmp ^= lsb
        p6_of.append(nb)
    edges = list(G.edges())
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            T = free[j]
            if T & nbS:
                continue
            U = S | T
            if all(((U >> a) & 1) or ((U >> b) & 1) for a, b in edges):
                return False, amax, (S, T)
    return True, amax, None

def deg9_sat_edge(G):
    """Check if G has an edge uv with deg(u)=9 and deg(v)=9, AND P7-free max inside Q \\ S9 < need/2."""
    n, adj = adj_masks(G)
    e = G.number_of_edges()
    s9 = [v for v in range(n) if adj[v].bit_count() == 9]
    sat_edge = None
    for i, u in enumerate(s9):
        for v in s9[i+1:]:
            if (adj[u] >> v) & 1:
                sat_edge = (u, v)
                break
        if sat_edge:
            break
    if not sat_edge:
        return False, None
    # Since no x in U or w outside Q can be adj to u or v (deg 9 saturated),
    # NO C-edge xw can leave U u Q (contradicts SC with uv in C).
    # Also N_G(x) cap Q <= Q \ S9, and is P7-free in G!
    pl = path_len_masks(n, adj, max_k=7)
    p7 = [0] * n
    for i in range(n):
        for j in range(n):
            if i != j and ((pl[i][j] >> 7) & 1):
                p7[i] |= 1 << j
    rem = [v for v in range(n) if v not in s9]
    amax = 0
    def ef(idx, cur, blk):
        nonlocal amax
        c = cur.bit_count()
        if c > amax:
            amax = c
        for j in range(idx, len(rem)):
            u = rem[j]
            if not ((blk >> u) & 1):
                ef(j + 1, cur | (1 << u), blk | p7[u])
    ef(0, 0, 0)
    min_need = 43 - (0 if e <= 25 else 1) - e
    return (2 * amax < min_need), (sat_edge, s9, amax, min_need)

print("=== 1. genc8d7 counts & disconnected graphs ===", flush=True)
for n, emin, emax in [(9, 19, 30), (10, 22, 30), (11, 25, 40)]:
    all_g = run_genc8d7(n, emin, emax, connected=False)
    conn_g = [g for g in all_g if nx.is_connected(g)]
    disc_g = [g for g in all_g if not nx.is_connected(g)]
    print(f"  n={n} e={emin}..{emax}: all={len(all_g)}, conn={len(conn_g)}, disc={len(disc_g)}")
    print(f"    by e (all): {dict(sorted(Counter(g.number_of_edges() for g in all_g).items()))}")
    for i, g in enumerate(disc_g):
        cs = [(len(c), g.subgraph(c).number_of_edges()) for c in nx.connected_components(g)]
        print(f"    disc #{i}: e={g.number_of_edges()}, comps={sorted(cs, reverse=True)}, degs={sorted((d for _,d in g.degree()), reverse=True)}")
    if n == 11:
        g11_all = all_g
    elif n == 10:
        g10_all = all_g
    elif n == 9:
        g9_all = all_g

print("\n=== 2. Check ALL 11v e>=25 graphs (885 all) ===", flush=True)
by_reason = Counter()
survs11 = []
e27_open = []
for idx, g in enumerate(g11_all):
    e = g.number_of_edges()
    sc = graph_sc_cut(g)
    if sc is not None:
        by_reason[(e, "sc_cut_" + sc[0])] += 1
        continue
    if e >= 27:
        e27_open.append((idx, e, sorted((d for _,d in g.degree()), reverse=True)))
    ok_qh, amax, _ = qh_25(g)
    if ok_qh:
        by_reason[(e, "qh25")] += 1
        continue
    by_reason[(e, "SURV")] += 1
    survs11.append((idx, e, g, amax))

for k, v in sorted(by_reason.items()):
    print(f"  e={k[0]} {k[1]:18s}: {v}")
print(f"  e>=27 NOT killed by SC-cut alone: {len(e27_open)} {e27_open[:5]}")
print(f"  11v survivors after SC-cut + QH25: {len(survs11)}")
for idx, e, g, amax in survs11:
    degs = sorted((d for _, d in g.degree()), reverse=True)
    ok_d9, info_d9 = deg9_sat_edge(g)
    # Check min_vc
    es = list(g.edges())
    tau = next(k for k in range(1, 12) if any(all(a in S or b in S for a, b in es) for S in itertools.combinations(range(11), k)))
    print(f"    surv idx={idx}: e={e}, degs={degs}, tau={tau}, amax={amax}, deg9_sat_edge={ok_d9} {info_d9}")

print("\n=== 3. Check ALL 10v e=25 graphs ===", flush=True)
for idx, g in enumerate(g10_all):
    if g.number_of_edges() >= 25:
        sc = graph_sc_cut(g)
        ok_qh, amax, _ = qh_25(g)
        print(f"  10v e={g.number_of_edges()} idx={idx}: degs={sorted((d for _,d in g.degree()), reverse=True)}, sc={sc is not None}, qh25={ok_qh} (amax={amax})")

print("\n=== 4. Check ALL 9v e=22 + K3 ([4,1]) ===", flush=True)
K3 = nx.complete_graph(3)
n9_22 = [g for g in g9_all if g.number_of_edges() >= 22]
print(f"  9v e>=22 count: {len(n9_22)}")
for i, g in enumerate(n9_22):
    H = nx.disjoint_union(g, K3)
    sc = graph_sc_cut(H)
    ok_qh, amax, _ = qh_25(H)
    print(f"    9v e={g.number_of_edges()} #{i} + K3: sc={sc is not None}, qh25={ok_qh} (amax={amax})")

print("\n=== 5. Check (1,6) [3,3], 7+6, 7+7, 8+6 AND (2,5) [3,2] ===", flush=True)
atlas_by_n = {n: [g for g in graph_atlas_g() if g.number_of_nodes() == n] for n in (5, 6, 7)}
# 5a. [3,3]: 7v e=17
g7_17 = [g for g in atlas_by_n[7] if g.number_of_edges() == 17]
p4_all_7_17 = 0
for g in g7_17:
    n, adj = adj_masks(g)
    pl = path_len_masks(n, adj, max_k=4)
    if all((pl[i][j] >> 4) & 1 for i in range(7) for j in range(i+1, 7)) and min_vc_ge2_sub(adj, list(range(7))):
        p4_all_7_17 += 1
print(f"  (1,6) [3,3] 7v e=17: {len(g7_17)} graphs, {p4_all_7_17}/{len(g7_17)} have tau>=2 and all-pairs P4 (instant P4+P4 SC-cut!)")

# 5b. (1,6) 12v cut-split 7+6: A0 on 6v with e>=12 vs B0 in {K5, K5-e}
g6_12 = [g for g in atlas_by_n[6] if g.number_of_edges() >= 12]
K5 = nx.complete_graph(5)
K5me = K5.copy(); K5me.remove_edge(0, 1)
ok_76 = 0; tot_76 = 0
for g6 in g6_12:
    n6, adj6 = adj_masks(g6)
    for bname, g5 in [("K5", K5), ("K5-e", K5me)]:
        n5, adj5 = adj_masks(g5)
        tot_76 += 1
        if pair_sc_cut(adj6, list(range(6)), adj5, list(range(5))):
            ok_76 += 1
print(f"  (1,6) 12v 7+6 abstract (6v e>=12 [{len(g6_12)} gs] vs K5/K5-e): {ok_76}/{tot_76} killed by SC-cut")

# 5c. (1,6) 13v cut-split 8+6: A0 on 7v with e>=15 and delta>=3 (vs without delta>=3 using 2-core) vs K5
g7_15_d3 = [g for g in atlas_by_n[7] if g.number_of_edges() >= 15 and min(d for _, d in g.degree()) >= 3]
ok_86 = 0
n5, adj5 = adj_masks(K5)
for g7 in g7_15_d3:
    n7, adj7 = adj_masks(g7)
    if pair_sc_cut(adj7, list(range(7)), adj5, list(range(5))):
        ok_86 += 1
print(f"  (1,6) 13v 8+6 abstract (7v e>=15, delta>=3 [{len(g7_15_d3)} gs] vs K5): {ok_86}/{len(g7_15_d3)} killed by SC-cut")

# 5d. (1,6) 13v cut-split 7+7: A0, B0 on 6v with delta>=3, e(A0)>=11, e(B0)>=11, e(A0)+e(B0)>=25
g6_11_d3 = [g for g in atlas_by_n[6] if g.number_of_edges() >= 11 and min(d for _, d in g.degree()) >= 3]
ok_77 = 0; tot_77 = 0
for i, ga in enumerate(g6_11_d3):
    _, adja = adj_masks(ga)
    for j in range(i, len(g6_11_d3)):
        gb = g6_11_d3[j]
        if ga.number_of_edges() + gb.number_of_edges() < 25:
            continue
        _, adjb = adj_masks(gb)
        tot_77 += 1
        if pair_sc_cut(adja, list(range(6)), adjb, list(range(6))):
            ok_77 += 1
print(f"  (1,6) 13v 7+7 abstract (6v delta>=3, eA+eB>=25 [{len(g6_11_d3)} gs]): {ok_77}/{tot_77} killed by SC-cut")

# 5e. (2,5) [3,2]: 7v (e in 15..17) + 5v (e in 8..10) with e1+e2>=25, AND 6v (e=15) + 5v (e=10)
g7_15_17 = [g for g in atlas_by_n[7] if 15 <= g.number_of_edges() <= 17]
g5_8_10 = [g for g in atlas_by_n[5] if 8 <= g.number_of_edges() <= 10]
ok_32 = 0; tot_32 = 0; fail_32 = []
for g7 in g7_15_17:
    _, adj7 = adj_masks(g7)
    # 2-core of g7
    vs = set(range(7))
    while True:
        rem = [v for v in vs if sum(1 for u in vs if (adj7[v] >> u) & 1) < 2]
        if not rem: break
        for v in rem: vs.remove(v)
    c7 = sorted(vs)
    for g5 in g5_8_10:
        if g7.number_of_edges() + g5.number_of_edges() < 25:
            continue
        _, adj5 = adj_masks(g5)
        tot_32 += 1
        if pair_sc_cut(adj7, c7, adj5, list(range(5))):
            ok_32 += 1
        else:
            fail_32.append((g7.number_of_edges(), g5.number_of_edges(), sorted(d for _,d in g7.degree()), sorted(d for _,d in g5.degree())))
print(f"  (2,5) [3,2] (7v e=15..17 2-core vs 5v e=8..10, sum>=25): {ok_32}/{tot_32} killed by SC-cut, fails={fail_32}")
