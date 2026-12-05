# Neon brainstorm/plan, not a proof; native review pending
"""Measure exterior cells at Delta=9: SCCyc(9..15) tree sizes, circumference<=7 + strong-clique filter + QH on (3,3), (3,4), (2,5), (1,6)."""

import itertools
import time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

D = 9

# --- 1. Exact branching tree size for SCCyc(L) (L=9..15): no C8-free graph has a strong-clique C_L ---
print("=== 1. Branching-tree certificate size for Strong-Clique C_L (L = 9..15) ===")
def sccyc_tree_size(L):
    # State: bitmasks A (added non-cycle chords), F (forbidden non-cycle chords).
    # Cycle edges: (i, (i+1)%L) always present.
    # Pre-index non-cycle pairs:
    cyc_set = {tuple(sorted((i, (i + 1) % L))) for i in range(L)}
    noncyc = [(u, v) for u in range(L) for v in range(u + 1, L) if (u, v) not in cyc_set]
    pidx = {e: i for i, e in enumerate(noncyc)}
    M = len(noncyc)

    # Strong-clique clauses: each is a tuple of pair indices (size 4) that must have at least one true
    sc_clauses = []
    for i in range(L):
        a, b = i, (i + 1) % L
        for j in range(i + 2, L):
            c, d = j, (j + 1) % L
            if len({a, b, c, d}) < 4: continue
            pairs = [tuple(sorted((p, q))) for p in (a, b) for q in (c, d)]
            if any(p in cyc_set for p in pairs): continue
            sc_clauses.append(tuple(pidx[p] for p in pairs))

    # Build adjacency mask from A
    base_adj = [0] * L
    for u, v in cyc_set:
        base_adj[u] |= (1 << v)
        base_adj[v] |= (1 << u)

    def has_path7(adj, u, v):
        # 7-edge simple path u..v (so adding uv makes C8)
        # BFS/DFS with bitmasks
        stack = [(u, 1 << u, 0)]
        while stack:
            x, mask, d = stack.pop()
            if d == 6:
                if (adj[x] >> v) & 1:
                    return True
                continue
            rem = adj[x] & ~mask & ~(1 << v)
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
        return False

    nodes = 0
    leaves = 0
    forbids = 0

    def dfs(A, F, adj):
        nonlocal nodes, leaves, forbids
        nodes += 1
        # Propagate: forbid any undecided pair whose addition creates a C8
        # Also unit-propagate sc_clauses!
        changed = True
        while changed:
            changed = False
            # 1. C8 forbids on undecided pairs
            undec = ((1 << M) - 1) ^ (A | F)
            tmp = undec
            while tmp:
                lsb = tmp & -tmp
                idx = lsb.bit_length() - 1
                tmp ^= lsb
                u, v = noncyc[idx]
                if has_path7(adj, u, v):
                    F |= lsb
                    forbids += 1
                    changed = True
            # 2. Check clauses: empty -> leaf; unit -> force add (or check C8!)
            for cl in sc_clauses:
                sat = False
                open_lits = []
                for idx in cl:
                    if (A >> idx) & 1:
                        sat = True; break
                    if not ((F >> idx) & 1):
                        open_lits.append(idx)
                if sat: continue
                if len(open_lits) == 0:
                    leaves += 1
                    return True
                if len(open_lits) == 1:
                    idx = open_lits[0]
                    u, v = noncyc[idx]
                    if has_path7(adj, u, v):
                        forbids += 1
                        leaves += 1
                        return True
                    A |= (1 << idx)
                    adj = list(adj)
                    adj[u] |= (1 << v); adj[v] |= (1 << u)
                    changed = True
                    break
        # Pick smallest unsatisfied clause to branch on (like ChordSound / DPLL!)
        best_cl = None
        best_len = 99
        for cl in sc_clauses:
            sat = False
            open_lits = []
            for idx in cl:
                if (A >> idx) & 1:
                    sat = True; break
                if not ((F >> idx) & 1):
                    open_lits.append(idx)
            if sat: continue
            if len(open_lits) < best_len:
                best_len = len(open_lits); best_cl = open_lits
                if best_len == 2: break
        if best_cl is None:
            # All clauses satisfied without C8 -> SAT!
            return False
        # Branch: first open literal in best_cl added, next forbids previous and adds next, etc.
        F_cur = F
        for idx in best_cl:
            u, v = noncyc[idx]
            if not has_path7(adj, u, v):
                adj2 = list(adj)
                adj2[u] |= (1 << v); adj2[v] |= (1 << u)
                if not dfs(A | (1 << idx), F_cur, adj2):
                    return False
            else:
                forbids += 1
                leaves += 1
            F_cur |= (1 << idx)
        return True

    t0 = time.time()
    ok = dfs(0, 0, base_adj)
    return ok, nodes, leaves, forbids, time.time() - t0

for L in range(9, 16):
    ok, nodes, leaves, forbids, dt = sccyc_tree_size(L)
    print(f"  SCCyc({L:2d}): proved={ok} | nodes={nodes:6d} | leaves={leaves:6d} | C8-forbids={forbids:6d} ({dt:.3f}s)", flush=True)

# --- 2. Helper: exact circumference <= 7 check & path lengths & strong-clique cut-vertex check ---
def has_cycle_ge8(G):
    # Check if G has ANY simple cycle of length >= 8 (in our graphs C8 is already absent, so >= 9)
    # Only inside biconnected components of size >= 8!
    for comp in nx.biconnected_components(G):
        if len(comp) < 8:
            continue
        H = G.subgraph(comp)
        nodes = list(H.nodes())
        idx = {u: i for i, u in enumerate(nodes)}
        n = len(nodes)
        adj = [0] * n
        for u, v in H.edges():
            a, b = idx[u], idx[v]
            adj[a] |= (1 << b); adj[b] |= (1 << a)
        # DFS for cycle of length >= 8 starting at u (lowest index)
        for u in range(n - 7):
            nbrs = adj[u] >> (u + 1)
            if nbrs.bit_count() < 2: continue
            nbr_mask = adj[u] & ~((1 << (u + 1)) - 1)
            tmp = nbr_mask
            while tmp:
                lsb = tmp & -tmp
                w1 = lsb.bit_length() - 1
                tmp ^= lsb
                stack = [(w1, (1 << u) | lsb, 2)]
                while stack:
                    x, mask, length = stack.pop()
                    if length >= 8:
                        # check if x is adj to u? Wait: we want cycle length >= 8, so at length >= 7 check adj to nbr_mask?
                        # Actually simpler: if length >= 8 and (adj[x] >> u) & 1 -> found cycle of length `length`!
                        pass
                    if length >= 7:
                        # closing via y in nbr_mask with y > w1 makes cycle of length `length + 1 >= 8`
                        close = adj[x] & nbr_mask & ~mask & ~((1 << (w1 + 1)) - 1)
                        if close:
                            return True
                    # extend
                    nxt = adj[x] & ~mask & ~((1 << (u + 1)) - 1)
                    while nxt:
                        l2 = nxt & -nxt
                        y = l2.bit_length() - 1
                        nxt ^= l2
                        stack.append((y, mask | l2, length + 1))
    return False

def load_g6(path):
    res = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"): continue
            res.append(nx.from_graph6_bytes(line.encode()))
    return res

def paths_k_mask(G, k):
    # Return set of frozenset({u,v}) joined by a k-vertex simple path in G
    nodes = list(G.nodes())
    idx = {u: i for i, u in enumerate(nodes)}
    n = len(nodes)
    adj = [0] * n
    for u, v in G.edges():
        a, b = idx[u], idx[v]
        adj[a] |= (1 << b); adj[b] |= (1 << a)
    P = set()
    for s in range(n):
        stack = [(s, 1 << s, 1)]
        while stack:
            x, mask, d = stack.pop()
            if d == k:
                if s < x: P.add((s, x))
                continue
            rem = adj[x] & ~mask
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                stack.append((y, mask | lsb, d + 1))
    return P

def qh_analyse(G):
    # Returns (A, pairOK) for graph G on vertices 0..n-1
    nodes = list(G.nodes())
    n = len(nodes)
    idx = {u: i for i, u in enumerate(nodes)}
    edges = [(idx[u], idx[v]) for u, v in G.edges()]
    P7 = paths_k_mask(G, 7)
    P6 = paths_k_mask(G, 6)
    p7_adj = [0] * n
    for a, b in P7: p7_adj[a] |= (1 << b); p7_adj[b] |= (1 << a)
    p6_adj = [0] * n
    for a, b in P6: p6_adj[a] |= (1 << b); p6_adj[b] |= (1 << a)

    # Enumerate P7-free subsets by DFS (independent sets of P7 graph!)
    free = []
    def enum_free(v, cur, blocked):
        free.append(cur)
        for u in range(v, n):
            if not ((blocked >> u) & 1):
                enum_free(u + 1, cur | (1 << u), blocked | p7_adj[u])
    enum_free(0, 0, 0)
    A = max(m.bit_count() for m in free)

    # Check if any pair (S, T) in free x free covers all edges and has no P6 between p in S, q in T (p != q)
    # Precompute for each S: its P6-neighborhood mask excluding self? No: for p in S, q in T, p!=q, (p,q) in P6
    # means T cannot intersect (union_{p in S} p6_adj[p])? Careful: p != q is automatic since p6_adj has no self-loops!
    # Wait: if p in S and q in T and (p,q) in P6, since P6 has no self-loops, p != q is AUTOMATIC!
    # So T must be disjoint from P6_nbhd(S) = OR_{p in S} p6_adj[p]!
    p6_of = []
    for S in free:
        nb = 0; tmp = S
        while tmp:
            lsb = tmp & -tmp
            p = lsb.bit_length() - 1
            tmp ^= lsb
            nb |= p6_adj[p]
        p6_of.append(nb)

    # Also precompute minimal vertex covers or just test cover directly
    def is_cover(mask):
        for a, b in edges:
            if not (((mask >> a) & 1) or ((mask >> b) & 1)):
                return False
        return True

    pairOK = False
    for i, S in enumerate(free):
        nbS = p6_of[i]
        for j in range(i, len(free)):
            T = free[j]
            if T & nbS: continue
            if is_cover(S | T):
                pairOK = True; break
        if pairOK: break
    return A, pairOK

def min_vertex_cover_ge2(G):
    # True iff tau(G) >= 2 (i.e. G has edges and no single vertex covers all edges)
    E = list(G.edges())
    if not E: return False
    for v in G.nodes():
        if all(v in e for e in E):
            return False
    return True

def cut_split_kills_sc(G):
    # Sound check: does G have a cut vertex s (or disconnected split) into A', B' (disjoint, both non-empty)
    # where tau(G[A']) >= 2 and tau(G[B']) >= 2 (so strong clique forces a cross-matching of size >= 2 between A' and B'),
    # AND for EVERY two distinct pairs (a1,a2) in A' and (b1,b2) in B', there exist path lengths ja in A' (a1..a2) and jb in B' (b1..b2) with ja + jb == 8?
    # Even simpler: check if ALL pairs in A' have P4 and ALL pairs in B' have P4 (or P5 + P3, etc.)!
    cuts = list(nx.articulation_points(G))
    for s in cuts:
        H = G.copy(); H.remove_node(s)
        comps = list(nx.connected_components(H))
        if len(comps) < 2: continue
        # Try bipartitioning comps into A' (largest) and B' (rest)
        comps.sort(key=len, reverse=True)
        A = H.subgraph(comps[0])
        B = H.subgraph(set().union(*comps[1:]))
        if not (min_vertex_cover_ge2(A) and min_vertex_cover_ge2(B)):
            continue
        # Compute available path lengths between every pair in A and every pair in B
        # Check if for EVERY unordered pair {a1, a2} in A and {b1, b2} in B (or wait: cross matching endpoints must have deg >= 1 in A/B? Actually could hit isolated vertex if we didn't restrict to non-isolated; restricting to non-isolated vertices of A and B is sound since every matching edge joins endpoints of C-edges? Wait: NO! The cross G-edge joins endpoints of C-edges in A and B, so both endpoints HAVE C-degree >= 1 in A and B respectively!).
        An = [v for v in A.nodes() if A.degree(v) >= 1]
        Bn = [v for v in B.nodes() if B.degree(v) >= 1]
        Asub = A.subgraph(An); Bsub = B.subgraph(Bn)
        # Reindex
        def pair_lens(sub):
            ns = list(sub.nodes()); idx = {v: i for i, v in enumerate(ns)}; m = len(ns)
            pl = [[0]*m for _ in range(m)]
            for k in range(2, min(m, 6) + 1):
                for a, b in paths_k_mask(sub, k):
                    pl[a][b] |= (1 << k); pl[b][a] |= (1 << k)
            return m, pl
        mA, plA = pair_lens(Asub)
        mB, plB = pair_lens(Bsub)
        # Check if for ALL distinct a1, a2 in Asub and distinct b1, b2 in Bsub, there is k in 2..6 with k in plA[a1][a2] and (8-k) in plB[b1][b2]
        # Wait: even stronger! Since tau(A) >= 2 and tau(B) >= 2, we get a cross matching a1~b1, a2~b2 where a1,a2 in An, b1,b2 in Bn.
        # Check worst-case (universal over all pairs {a1,a2} and {b1,b2}):
        ok_all = True
        for a1 in range(mA):
            for a2 in range(a1 + 1, mA):
                maskA = plA[a1][a2]
                # Need maskB to have (8-k) for some k in maskA -> reverse bits
                needB = 0
                for k in range(2, 7):
                    if (maskA >> k) & 1: needB |= (1 << (8 - k))
                for b1 in range(mB):
                    for b2 in range(b1 + 1, mB):
                        if not (plB[b1][b2] & needB):
                            ok_all = False; break
                    if not ok_all: break
                if not ok_all: break
            if not ok_all: break
        if ok_all:
            return True
    return False

print("\n=== 2. Cell (3,3) at Delta=9: 7-vertex Q with e in {16, 17} (31 graphs) ===")
for e in [17, 16]:
    gs = [g for g in graph_atlas_g() if g.number_of_nodes() == 7 and g.number_of_edges() == e and nx.is_connected(g)]
    qh_cl = 0; qh_op = []
    for idx, g in enumerate(gs):
        A, pairOK = qh_analyse(g)
        # At (3,3): need = 43 - e(G[U]) - e, with e(G[U]) <= e - 16? Actually max sum n = 27 - 2*e(G[U]),
        # so violation requires sum n >= 43 - e(G[U]) - e and e(G[U]) <= e - 16 (since 27 - e(G[U]) + e >= 43).
        # If not pairOK, every x in U has n_x <= A, so 3*A >= 43 - e(G[U]) - e for some e(G[U]) in 0..min(3, e-16).
        # Closed if (not pairOK) and 3*A < 43 - min(3, e - 16) - e = 43 - (e - 16) - e? Wait:
        # Specifically for e=16: e(G[U])=0, need=27, so closed if 3*A < 27 (i.e. A <= 8 -> ALWAYS true since |Q|=7!!).
        # For e=17: e(G[U]) in {0,1}, need in {26,25}, so closed if 3*A < 25 (i.e. A <= 8 -> ALWAYS true since |Q|=7!!).
        if not pairOK and 3 * A < 43 - min(3, e - 16) - e:
            qh_cl += 1
        else:
            qh_op.append((idx, A, pairOK))
    print(f"  (3,3) 7v e={e}: total={len(gs)}, QH-closed={qh_cl}, QH-open={len(qh_op)} {qh_op[:5]}")

print("\n=== 3. Cell (3,4) at Delta=9: 8v (16..19) & 9v (16..22) under circ<=7, SC-cut, and QH ===")
for n, es in [(8, [19, 18, 17, 16]), (9, [22, 21, 20, 19, 18, 17, 16])]:
    print(f"\n--- (3,4) n={n} ---")
    tot_all = tot_c7 = tot_qh_open = 0
    for e in es:
        gs = load_g6(f"/tmp/k4d9/d7_n{n}_e{e}.g6")
        c7_list = [g for g in gs if not has_cycle_ge8(g)]
        qh_cl = 0; cut_cl = 0; surv = 0
        # For (3,4) at D=9: max e(G[U]) = min(3, e - 16), min need = 43 - min(3, e-16) - e
        min_need = 43 - min(3, e - 16) - e
        for g in c7_list:
            if cut_split_kills_sc(g):
                cut_cl += 1; continue
            A, pairOK = qh_analyse(g)
            if (not pairOK) and (3 * A < min_need):
                qh_cl += 1
            else:
                surv += 1
        tot_all += len(gs); tot_c7 += len(c7_list); tot_qh_open += surv
        print(f"  n={n} e={e:2d}: geng={len(gs):4d} -> circ<=7:{len(c7_list):4d} -> SC-cut:{cut_cl:4d}, QH-closed:{qh_cl:4d}, SURV:{surv:4d}", flush=True)
    print(f"  TOTAL n={n}: geng={tot_all}, circ<=7={tot_c7}, SURV(after SC-cut + QH)={tot_qh_open}")

print("\n=== 4. Cell (2,5) at Delta=9: 10v (25) & 11v (25..29) under circ<=7, SC-cut, and QH ===")
for n, es in [(10, [25]), (11, [29, 28, 27, 26, 25])]:
    print(f"\n--- (2,5) n={n} ---")
    tot_all = tot_c7 = tot_surv = 0
    for e in es:
        gs = load_g6(f"/tmp/k4d9/d7_n{n}_e{e}.g6")
        c7_list = [g for g in gs if not has_cycle_ge8(g)]
        cut_cl = 0; qh_cl = 0; surv = 0
        # For (2,5) at D=9: max e(G[U]) = min(1, e - 25), min need = 43 - min(1, e-25) - e
        min_need = 43 - min(1, e - 25) - e
        for g in c7_list:
            if cut_split_kills_sc(g):
                cut_cl += 1; continue
            A, pairOK = qh_analyse(g)
            if (not pairOK) and (2 * A < min_need):
                qh_cl += 1
            else:
                surv += 1
        tot_all += len(gs); tot_c7 += len(c7_list); tot_surv += surv
        print(f"  n={n} e={e:2d}: geng={len(gs):4d} -> circ<=7:{len(c7_list):4d} -> SC-cut:{cut_cl:4d}, QH-closed:{qh_cl:4d}, SURV:{surv:4d}", flush=True)
    print(f"  TOTAL n={n}: geng={tot_all}, circ<=7={tot_c7}, SURV={tot_surv}")
