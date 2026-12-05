# Neon gate-0A work, not a proof; native review pending
"""Comprehensive soundness self-tests for Gate 0A:
Part A: Rule-by-rule pattern-to-C8 brute-force concrete graph tests (including all 141 Delta=9 + 13 Delta=10 certs
        and adversarial subcase-forcing abstract patterns).
Part B: Randomized ground-truth tests on real C8-free graphs with Delta <= 9, |U| = 7, strong clique C meeting U
        (random, F-class-targeted adversarial saturation, and structured near-extremal perturbations).
"""

import json
import random
import itertools
import collections
import time

from gate0a import (
    ORBITS141_PATH,
    BAD13_PATH,
    RESULTS_PATH,
    build_adj,
    sl_and_tp_bounds,
    solve_orbit,
    verify_cert,
    RULE_SEARCHERS,
)


def find_c8(n, adj_mask):
    """Exact brute-force C8 finder returning an explicit 8-vertex cycle tuple, or None if C8-free."""
    # Prune degree < 2 iteratively (vertices of degree < 2 cannot lie on any cycle)
    active = (1 << n) - 1
    changed = True
    while changed:
        changed = False
        tmp = active
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if (adj_mask[v] & active).bit_count() < 2:
                active ^= lsb
                changed = True
    if active.bit_count() < 8:
        return None
    # Search simple 8-cycles starting at minimum vertex st
    verts = []
    tmp = active
    while tmp:
        lsb = tmp & -tmp
        verts.append(lsb.bit_length() - 1)
        tmp ^= lsb
    # Order neighbors so dense vertices explored quickly
    for idx_s, st in enumerate(verts):
        if len(verts) - idx_s < 8:
            break
        # Allowed vertices are strictly > st and active
        allowed = active & ~((1 << (st + 1)) - 1)
        st_nbrs = adj_mask[st] & allowed
        if st_nbrs.bit_count() < 2:
            continue
        # DFS of depth 8: path = [st, v1, v2, v3, v4, v5, v6, v7] with v7 ~ st and v1 < v7 to halve symmetry
        # Actually plain DFS from st with allowed vertices is super fast
        stack = [(st, 1 << st, 1, [st])]
        while stack:
            x, vis, d, path = stack.pop()
            if d == 7:
                # Need y in adj[x] & st_nbrs & ~vis
                cand = adj_mask[x] & st_nbrs & ~vis
                if cand:
                    y = (cand & -cand).bit_length() - 1
                    cyc = path + [y]
                    # Double-check cycle validity explicitly!
                    assert len(cyc) == 8 and len(set(cyc)) == 8
                    for i in range(8):
                        a, b = cyc[i], cyc[(i + 1) % 8]
                        assert (adj_mask[a] >> b) & 1
                    return tuple(cyc)
                continue
            rem = adj_mask[x] & allowed & ~vis
            while rem:
                lsb = rem & -rem
                y = lsb.bit_length() - 1
                rem ^= lsb
                stack.append((y, vis | lsb, d + 1, path + [y]))
    return None


def is_strong_clique(n, adj_mask, c_edges):
    """Verify C <= G and every pair of C-edges shares a vertex or is joined by a G-edge."""
    for a, b in c_edges:
        if not ((adj_mask[a] >> b) & 1):
            return False
    m = len(c_edges)
    for i in range(m):
        a, b = c_edges[i]
        for j in range(i + 1, m):
            c, d = c_edges[j]
            if a == c or a == d or b == c or b == d:
                continue
            if ((adj_mask[a] >> c) & 1) or ((adj_mask[a] >> d) & 1) or \
               ((adj_mask[b] >> c) & 1) or ((adj_mask[b] >> d) & 1):
                continue
            return False
    return True


def build_minimal_sc_graph(gu_edges, nw_sets, x_sets, W_size):
    """Build concrete graph on U={0..6} union W={7..7+W_size-1} with:
      - G[U] = gu_edges (exact)
      - N_W(u) = nw_sets[u] (subset of 0..W_size-1), X_u = x_sets[u] <= nw_sets[u]
      - C = { (u, 7+w) : u in U, w in x_sets[u] }  (NOTE: C_in = 0!)
      - G[W] = MINIMAL edges forced by strong-cliqueness of C (zero extraneous edges!).
    """
    n = 7 + W_size
    adj = [0] * n
    for a, b in gu_edges:
        adj[a] |= (1 << b)
        adj[b] |= (1 << a)
    c_edges = []
    for u in range(7):
        assert x_sets[u].issubset(nw_sets[u])
        for w in nw_sets[u]:
            ww = 7 + w
            adj[u] |= (1 << ww)
            adj[ww] |= (1 << u)
        for w in x_sets[u]:
            c_edges.append((u, 7 + w))
    # Add minimal forced W-W edges for strong cliqueness
    for u1 in range(7):
        for u2 in range(u1 + 1, 7):
            if (adj[u1] >> u2) & 1:
                continue
            A = [w for w in x_sets[u1] if w not in nw_sets[u2]]
            B = [w for w in x_sets[u2] if w not in nw_sets[u1]]
            for w1 in A:
                ww1 = 7 + w1
                for w2 in B:
                    ww2 = 7 + w2
                    if ww1 != ww2:
                        adj[ww1] |= (1 << ww2)
                        adj[ww2] |= (1 << ww1)
    assert is_strong_clique(n, adj, c_edges), "Minimal SC construction failed SC check!"
    return n, adj, c_edges


def rand_subset(rng, pool, k):
    pool = list(pool)
    if k <= 0:
        return set()
    if k >= len(pool):
        return set(pool)
    return set(rng.sample(pool, k))


# ===========================================================================
# PART A: Rule-by-rule Pattern-to-C8 Concrete Graph Self-Tests
# ===========================================================================

def run_part_a(rng):
    print("=== Part A: Pattern-to-C8 Brute-Force Soundness Self-Tests ===")
    stats = collections.defaultdict(lambda: {"tested": 0, "c8_found": 0, "failed": 0})

    def check_concrete(rule_name, gu_edges, cap, m, nw_sets, x_sets, W_size):
        # Verify hypotheses of (G[U], cap, m)
        for u in range(7):
            assert len(x_sets[u]) >= m[u], f"x_set too small for {u}"
            assert len(nw_sets[u]) <= cap[u], f"nw_set exceeds cap for {u}"
            assert x_sets[u].issubset(nw_sets[u])
        n, adj, _ = build_minimal_sc_graph(gu_edges, nw_sets, x_sets, W_size)
        cyc = find_c8(n, adj)
        stats[rule_name]["tested"] += 1
        if cyc is not None:
            stats[rule_name]["c8_found"] += 1
        else:
            stats[rule_name]["failed"] += 1
            raise AssertionError(
                f"SOUNDNESS FAILURE in {rule_name}! gu={gu_edges}, cap={cap}, m={m}, "
                f"nw={nw_sets}, x={x_sets}"
            )

    # A1: Test EVERY ONE of the 141 Delta=9 certificates and 13 Delta=10 certificates
    # with multiple adversarial regimes (random, tight-overlap, singleton-collapse, empty-collapse, slack>0)
    with open(ORBITS141_PATH) as f:
        orbits141 = json.load(f)
    with open(RESULTS_PATH) as f:
        res_data = json.load(f)

    # Collect (gu_edges, cap, m, cert) for all 141 + 13
    all_certs = []
    for r in res_data["delta9"]["orbits"]:
        o = orbits141[r["idx"]]
        all_certs.append((o["GU_edges"], o["cap"], o["m"], r["cert"]))
    for r in res_data["delta10_calibration"]["vectors"]:
        all_certs.append((r["GU_edges"], r["cap"], r["m"], r["cert"]))

    for gu_edges, cap, m, cert in all_certs:
        rule = cert["rule"]
        # 1) 12 random unconstrained minimal-SC concrete realizations (varying W_size and slack)
        for trial in range(12):
            W_size = rng.randint(max(cap), max(cap) + 6)
            nw_sets = []
            x_sets = []
            for u in range(7):
                # Choose |N_W(u)| between m[u] and cap[u] (testing non-zero slack!)
                nw_sz = rng.randint(m[u], cap[u])
                nw = rand_subset(rng, range(W_size), nw_sz)
                xs = rand_subset(rng, nw, m[u])
                nw_sets.append(nw)
                x_sets.append(xs)
            check_concrete(rule, gu_edges, cap, m, nw_sets, x_sets, W_size)

        # 2) Rule-specific adversarial subcase-forcing trials on the actual certificate!
        if rule == "P5_Pair":
            v, x, y = cert["v"], cert["x"], cert["y"]
            # Force singleton collapse R_x = R_y = {0} (Case beta!)
            for trial in range(10):
                W_size = max(14, cap[v] + 6)
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                # Put 0 in N_W(v), N_W(x), N_W(y)
                nw_v = {0} | rand_subset(rng, range(1, W_size), rng.randint(m[v] - 1, cap[v] - 1))
                rem_non_v = [w for w in range(1, W_size) if w not in nw_v]
                if len(rem_non_v) < max(m[x], m[y]):
                    W_size += 10
                    rem_non_v = [w for w in range(1, W_size) if w not in nw_v]
                nw_x = {0} | rand_subset(rng, rem_non_v, rng.randint(m[x] - 1, min(cap[x] - 1, len(rem_non_v))))
                nw_y = {0} | rand_subset(rng, rem_non_v, rng.randint(m[y] - 1, min(cap[y] - 1, len(rem_non_v))))
                nw_sets[v], nw_sets[x], nw_sets[y] = nw_v, nw_x, nw_y
                x_sets[v] = rand_subset(rng, nw_v, m[v])
                x_sets[x] = rand_subset(rng, nw_x, m[x])
                x_sets[y] = rand_subset(rng, nw_y, m[y])
                for u in range(7):
                    if u not in (v, x, y):
                        nw_u = rand_subset(rng, range(W_size), rng.randint(m[u], cap[u]))
                        nw_sets[u] = nw_u
                        x_sets[u] = rand_subset(rng, nw_u, m[u])
                check_concrete(rule, gu_edges, cap, m, nw_sets, x_sets, W_size)

        elif rule == "P5P4_Pair":
            v, x, y = cert["v"], cert["x"], cert["y"]
            # Force (i) singleton collapse {0}, (ii) double empty, (iii) R_x=empty & |R_y|>=2, (iv) R_y=empty & |R_x|>=2
            for mode in ("singleton", "both_empty", "rx_empty", "ry_empty"):
                for trial in range(10):
                    W_size = 20
                    nw_sets = [set() for _ in range(7)]
                    x_sets = [set() for _ in range(7)]
                    if mode == "singleton":
                        nw_v = {0} | rand_subset(rng, range(1, 10), rng.randint(m[v] - 1, min(cap[v] - 1, 9)))
                        rem = [w for w in range(1, W_size) if w not in nw_v]
                        nw_x = {0} | rand_subset(rng, rem, rng.randint(m[x] - 1, min(cap[x] - 1, len(rem))))
                        nw_y = {0} | rand_subset(rng, rem, rng.randint(m[y] - 1, min(cap[y] - 1, len(rem))))
                    elif mode == "both_empty":
                        nw_v = rand_subset(rng, range(0, 10), rng.randint(m[v], min(cap[v], 10)))
                        rem = [w for w in range(W_size) if w not in nw_v]
                        nw_x = rand_subset(rng, rem, rng.randint(m[x], min(cap[x], len(rem))))
                        nw_y = rand_subset(rng, rem, rng.randint(m[y], min(cap[y], len(rem))))
                    elif mode == "rx_empty":
                        nw_v = rand_subset(rng, range(0, 10), rng.randint(max(2, m[v]), min(cap[v], 10)))
                        rem = [w for w in range(W_size) if w not in nw_v]
                        nw_x = rand_subset(rng, rem, rng.randint(m[x], min(cap[x], len(rem))))
                        ov = rand_subset(rng, nw_v, min(len(nw_v), max(2, rng.randint(2, min(len(nw_v), cap[y])))))
                        extra = max(0, rng.randint(max(0, m[y] - len(ov)), min(cap[y] - len(ov), len(rem))))
                        nw_y = ov | rand_subset(rng, rem, extra)
                    else:  # ry_empty
                        nw_v = rand_subset(rng, range(0, 10), rng.randint(max(2, m[v]), min(cap[v], 10)))
                        rem = [w for w in range(W_size) if w not in nw_v]
                        nw_y = rand_subset(rng, rem, rng.randint(m[y], min(cap[y], len(rem))))
                        ov = rand_subset(rng, nw_v, min(len(nw_v), max(2, rng.randint(2, min(len(nw_v), cap[x])))))
                        extra = max(0, rng.randint(max(0, m[x] - len(ov)), min(cap[x] - len(ov), len(rem))))
                        nw_x = ov | rand_subset(rng, rem, extra)
                    nw_sets[v], nw_sets[x], nw_sets[y] = nw_v, nw_x, nw_y
                    x_sets[v] = rand_subset(rng, nw_v, m[v])
                    x_sets[x] = rand_subset(rng, nw_x, m[x])
                    x_sets[y] = rand_subset(rng, nw_y, m[y])
                    for u in range(7):
                        if u not in (v, x, y):
                            nw_u = rand_subset(rng, range(W_size), rng.randint(m[u], cap[u]))
                            nw_sets[u] = nw_u
                            x_sets[u] = rand_subset(rng, nw_u, m[u])
                    check_concrete(rule, gu_edges, cap, m, nw_sets, x_sets, W_size)

        elif rule == "P4_Edge":
            v1, v2, a1, a2 = cert["v1"], cert["v2"], cert["a1"], cert["a2"]
            # Force singleton collapse R1 = R2 = {0} (Case beta!)
            for trial in range(30):
                W_size = 20
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                nw_v1 = {0} | rand_subset(rng, range(1, 9), rng.randint(m[v1] - 1, min(cap[v1] - 1, 8)))
                rem1 = [w for w in range(1, W_size) if w not in nw_v1]
                nw_a1 = {0} | rand_subset(rng, rem1, rng.randint(m[a1] - 1, min(cap[a1] - 1, len(rem1))))
                nw_v2 = {0} | rand_subset(rng, range(1, 10), rng.randint(m[v2] - 1, min(cap[v2] - 1, 9)))
                rem2 = [w for w in range(1, W_size) if w not in nw_v2]
                nw_a2 = {0} | rand_subset(rng, rem2, rng.randint(m[a2] - 1, min(cap[a2] - 1, len(rem2))))
                for u, nw_u in ((v1, nw_v1), (v2, nw_v2), (a1, nw_a1), (a2, nw_a2)):
                    nw_sets[u] = nw_u
                    x_sets[u] = rand_subset(rng, nw_u, m[u])
                for u in range(7):
                    if u not in (v1, v2, a1, a2):
                        nw_u = rand_subset(rng, range(W_size), rng.randint(m[u], cap[u]))
                        nw_sets[u] = nw_u
                        x_sets[u] = rand_subset(rng, nw_u, m[u])
                check_concrete(rule, gu_edges, cap, m, nw_sets, x_sets, W_size)

    # A2: Abstract bare-minimum hypothesis tests (ONLY the exact G[U] edges required by each rule, tightest m thresholds!)
    # 1) K13P bare-minimum: G[U] = ONLY edges {(1,2),(1,3),(1,4)} (star u0=1, leaves 2,3,4; v=0 isolated)
    #    Test tightest possible bounds: cap[0]=8, R=(3,3,3) (m=[5,0,5,5,5,0,0]), plus cap[0]=9, R=(3,3,4), R=(4,4,4)
    k13_gu = [[1, 2], [1, 3], [1, 4]]
    for cap0, m_vals in [(8, [5, 0, 5, 5, 5, 0, 0]), (9, [6, 0, 5, 5, 6, 0, 0]), (9, [6, 0, 6, 6, 6, 0, 0])]:
        cap = [cap0, 6, 8, 8, 8, 9, 9]
        for trial in range(250):
            W_size = rng.randint(cap0, cap0 + 4)
            nw_sets = [set() for _ in range(7)]
            x_sets = [set() for _ in range(7)]
            nw_sets[0] = rand_subset(rng, range(W_size), rng.randint(m_vals[0], cap0))
            x_sets[0] = rand_subset(rng, nw_sets[0], m_vals[0])
            for u in (2, 3, 4):
                # Force random overlap with nw_sets[0] (even allowing SL violations so SC forces W-W C8!)
                nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m_vals[u], cap[u]))
                x_sets[u] = rand_subset(rng, nw_sets[u], m_vals[u])
            check_concrete("K13P", k13_gu, cap, m_vals, nw_sets, x_sets, W_size)

    # 2) P3W bare-minimum: G[U] = EMPTY (ZERO edges in U!!), v=0, triple={1,2,3}
    #    Tight boundaries: (cap0=7, R=(3,4,5) -> m=[7,5,6,7]), (cap0=9, R=(5,5,5) -> m=[7,7,7,7]),
    #    (cap0=8, R=(4,4,5) -> m=[7,6,6,7]), (cap0=8, R=(3,5,6) -> m=[8,5,7,8])
    p3w_cases = [
        (7, [7, 5, 6, 7, 0, 0, 0]),
        (9, [7, 7, 7, 7, 0, 0, 0]),
        (8, [7, 6, 6, 7, 0, 0, 0]),
        (8, [8, 5, 7, 8, 0, 0, 0]),
    ]
    for cap0, m_vals in p3w_cases:
        cap = [cap0, 9, 9, 9, 9, 9, 9]
        for mode in ("random", "T0", "T1", "T2"):
            for trial in range(80):
                W_size = cap0 + rng.randint(0, 4)
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                nw0 = set(range(cap0))
                nw_sets[0] = nw0
                x_sets[0] = rand_subset(rng, nw0, m_vals[0])
                if mode == "random":
                    for u in (1, 2, 3):
                        nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m_vals[u], min(cap[u], W_size)))
                        x_sets[u] = rand_subset(rng, nw_sets[u], m_vals[u])
                else:
                    # Force R_u subset of nw0 with controlled triple intersection |T| = 0, 1, or 2
                    r_sizes = [m_vals[u] - 2 for u in (1, 2, 3)]
                    if mode == "T0":
                        # Put R1 and R2 disjoint from each other if possible? Just pick random subsets inside nw0 and keep |T|=0
                        for _ in range(50):
                            s1 = rand_subset(rng, nw0, r_sizes[0])
                            s2 = rand_subset(rng, nw0, r_sizes[1])
                            s3 = rand_subset(rng, nw0, r_sizes[2])
                            if len(s1 & s2 & s3) == 0:
                                break
                    elif mode == "T1":
                        for _ in range(50):
                            s1 = {0} | rand_subset(rng, range(1, cap0), r_sizes[0] - 1)
                            s2 = {0} | rand_subset(rng, range(1, cap0), r_sizes[1] - 1)
                            s3 = {0} | rand_subset(rng, range(1, cap0), r_sizes[2] - 1)
                            if len(s1 & s2 & s3) == 1:
                                break
                    else:  # T2
                        s1 = {0, 1} | rand_subset(rng, range(2, cap0), r_sizes[0] - 2)
                        s2 = {0, 1} | rand_subset(rng, range(2, cap0), r_sizes[1] - 2)
                        s3 = {0, 1} | rand_subset(rng, range(2, cap0), r_sizes[2] - 2)
                    W_use = W_size + 4
                    rem_out = list(range(cap0, W_use))
                    for u, su in ((1, s1), (2, s2), (3, s3)):
                        need_more = m_vals[u] - len(su)
                        nw_u = su | rand_subset(rng, rem_out, need_more)
                        nw_sets[u] = nw_u
                        x_sets[u] = set(nw_u)
                    W_size = W_use
                check_concrete("P3W", [], cap, m_vals, nw_sets, x_sets, W_size)

    # 3) P5_Pair bare-minimum:
    #    3a) 0 connectors: P5 = 1-2-3-4-5, v=0 isolated, m=[3,3,0,0,0,3,0]
    #    3b) 1 SL connector: P5 = 1-[c:4]-2-3-4 (r=4 -> m[1],m[2]>=6), v=0, m=[3,6,6,0,3,0,0]
    #    3c) 2 SL connectors: P5 = 1-[c:4]-2-[c:5]-3 (r1=4, r2=5 -> m[1]=6, m[2]=7, m[3]=7), v=0, m=[3,6,7,7,0,0,0]
    p5_bare = [
        ([[1, 2], [2, 3], [3, 4], [4, 5]], [3, 3, 0, 0, 0, 3, 0], 0, 1, 5),
        ([[2, 3], [3, 4]], [3, 6, 6, 0, 3, 0, 0], 0, 1, 4),
        ([], [3, 6, 7, 7, 0, 0, 0], 0, 1, 3),
    ]
    for gu, m_vals, v, x, y in p5_bare:
        cap = [9] * 7
        for mode in ("random", "singleton", "empty"):
            for trial in range(120):
                W_size = 16
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                if mode == "singleton":
                    nw_v = {0} | rand_subset(rng, range(1, 8), rng.randint(m_vals[v] - 1, 7))
                    rem = [w for w in range(1, W_size) if w not in nw_v]
                    nw_x = {0} | rand_subset(rng, rem, rng.randint(m_vals[x] - 1, min(8, len(rem))))
                    nw_y = {0} | rand_subset(rng, rem, rng.randint(m_vals[y] - 1, min(8, len(rem))))
                    nw_sets[v], nw_sets[x], nw_sets[y] = nw_v, nw_x, nw_y
                elif mode == "empty":
                    nw_v = rand_subset(rng, range(0, 7), rng.randint(m_vals[v], 7))
                    rem = [w for w in range(W_size) if w not in nw_v]
                    nw_x = rand_subset(rng, rem, rng.randint(m_vals[x], min(8, len(rem))))
                    nw_y = rand_subset(rng, rem, rng.randint(m_vals[y], min(8, len(rem))))
                    nw_sets[v], nw_sets[x], nw_sets[y] = nw_v, nw_x, nw_y
                else:
                    for u in (v, x, y):
                        nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m_vals[u], 9))
                for u in range(7):
                    if u not in (v, x, y) and m_vals[u] > 0:
                        nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m_vals[u], 9))
                    x_sets[u] = rand_subset(rng, nw_sets[u], m_vals[u])
                check_concrete("P5_Pair", gu, cap, m_vals, nw_sets, x_sets, W_size)

    # 4) P5P4_Pair bare-minimum:
    #    P5 = 1-2-3-4-5 AND P4 = 1-2-4-5, v=0, tightest m=[2,2,0,0,0,3,0]
    #    Plus 1-connector P5 = 1-[c:4]-2-3-4 and 0-conn P4 = 1-5-3-4, m=[2,6,6,0,3,0,0]
    p5p4_bare = [
        ([[1, 2], [2, 3], [3, 4], [4, 5], [2, 4]], [2, 2, 0, 0, 0, 3, 0], 0, 1, 5),
        ([[2, 3], [3, 4], [1, 5], [5, 3]], [2, 6, 6, 0, 3, 0, 0], 0, 1, 4),
    ]
    for gu, m_vals, v, x, y in p5p4_bare:
        cap = [9] * 7
        for mode in ("random", "singleton", "both_empty", "rx_empty_sub", "rx_empty_nonsub", "ry_empty"):
            for trial in range(100):
                W_size = 18
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                if mode == "singleton":
                    nw_v = {0} | rand_subset(rng, range(1, 8), rng.randint(m_vals[v] - 1, 7))
                    rem = [w for w in range(1, W_size) if w not in nw_v]
                    nw_x = {0} | rand_subset(rng, rem, rng.randint(m_vals[x] - 1, min(8, len(rem))))
                    nw_y = {0} | rand_subset(rng, rem, rng.randint(m_vals[y] - 1, min(8, len(rem))))
                elif mode == "both_empty":
                    nw_v = rand_subset(rng, range(0, 7), rng.randint(m_vals[v], 7))
                    rem = [w for w in range(W_size) if w not in nw_v]
                    nw_x = rand_subset(rng, rem, rng.randint(m_vals[x], min(8, len(rem))))
                    nw_y = rand_subset(rng, rem, rng.randint(m_vals[y], min(8, len(rem))))
                elif mode == "rx_empty_sub":
                    # X_v subset of R_y, R_x empty!
                    nw_v = {0, 1} | rand_subset(rng, range(2, 8), rng.randint(max(0, m_vals[v] - 2), 6))
                    rem = [w for w in range(W_size) if w not in nw_v]
                    nw_x = rand_subset(rng, rem, rng.randint(m_vals[x], min(8, len(rem))))
                    nw_y = {0, 1} | rand_subset(rng, rem, rng.randint(max(0, m_vals[y] - 2), min(7, len(rem))))
                elif mode == "rx_empty_nonsub":
                    nw_v = {0, 1, 2} | rand_subset(rng, range(3, 8), rng.randint(0, 5))
                    rem = [w for w in range(W_size) if w not in nw_v]
                    nw_x = rand_subset(rng, rem, rng.randint(m_vals[x], min(8, len(rem))))
                    nw_y = {0, 1} | rand_subset(rng, rem, rng.randint(max(0, m_vals[y] - 2), min(7, len(rem))))
                elif mode == "ry_empty":
                    nw_v = {0, 1} | rand_subset(rng, range(2, 8), rng.randint(max(0, m_vals[v] - 2), 6))
                    rem = [w for w in range(W_size) if w not in nw_v]
                    nw_y = rand_subset(rng, rem, rng.randint(m_vals[y], min(8, len(rem))))
                    nw_x = {0, 1} | rand_subset(rng, rem, rng.randint(max(0, m_vals[x] - 2), min(7, len(rem))))
                else:
                    nw_v = rand_subset(rng, range(W_size), rng.randint(m_vals[v], 9))
                    nw_x = rand_subset(rng, range(W_size), rng.randint(m_vals[x], 9))
                    nw_y = rand_subset(rng, range(W_size), rng.randint(m_vals[y], 9))
                nw_sets[v], nw_sets[x], nw_sets[y] = nw_v, nw_x, nw_y
                for u in range(7):
                    if u not in (v, x, y) and m_vals[u] > 0:
                        nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m_vals[u], 9))
                    x_sets[u] = rand_subset(rng, nw_sets[u], m_vals[u])
                check_concrete("P5P4_Pair", gu, cap, m_vals, nw_sets, x_sets, W_size)

    # 5) P4_Edge bare-minimum:
    #    e1=(0,1), e2=(2,3), P4=2-4-5-3 (0 connectors) AND P4=2-[c:3]-4-3 (1 connector, m[2]=5, m[4]=5)
    #    Test all 4 positions of the m=4 vertex!
    p4e_gu0 = [[0, 1], [2, 3], [2, 4], [4, 5], [5, 3]]
    for m4_vec in ([4, 3, 3, 3, 0, 0, 0], [3, 4, 3, 3, 0, 0, 0], [3, 3, 4, 3, 0, 0, 0], [3, 3, 3, 4, 0, 0, 0]):
        cap = [9] * 7
        for mode in ("random", "singleton", "singleton_overlap"):
            for trial in range(70):
                W_size = 16
                nw_sets = [set() for _ in range(7)]
                x_sets = [set() for _ in range(7)]
                if mode == "singleton":
                    nw_sets[0] = {0} | rand_subset(rng, range(1, 8), rng.randint(m4_vec[0] - 1, 7))
                    rem0 = [w for w in range(1, W_size) if w not in nw_sets[0]]
                    nw_sets[2] = {0} | rand_subset(rng, rem0, rng.randint(m4_vec[2] - 1, min(8, len(rem0))))
                    nw_sets[1] = {0} | rand_subset(rng, range(1, 9), rng.randint(m4_vec[1] - 1, 8))
                    rem1 = [w for w in range(1, W_size) if w not in nw_sets[1]]
                    nw_sets[3] = {0} | rand_subset(rng, rem1, rng.randint(m4_vec[3] - 1, min(8, len(rem1))))
                elif mode == "singleton_overlap":
                    # Maximize overlap between X0, X1 and between X2, X3 to stress distinctness of {w1,w2,p1,p2}!
                    nw_sets[0] = set(range(m4_vec[0]))
                    nw_sets[1] = set(range(m4_vec[1]))
                    nw_sets[2] = {0} | set(range(6, 6 + m4_vec[2] - 1))
                    nw_sets[3] = {0} | set(range(6, 6 + m4_vec[3] - 1))
                else:
                    for u in range(4):
                        nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m4_vec[u], 9))
                for u in range(4):
                    x_sets[u] = rand_subset(rng, nw_sets[u], m4_vec[u])
                check_concrete("P4_Edge", p4e_gu0, cap, m4_vec, nw_sets, x_sets, W_size)

    # Also test P4_Edge with 1 SL connector: e1=(0,1), e2=(2,3), P4=2-[c:3]-4-3 (m[2]=5, m[4]=5)
    p4e_gu1 = [[0, 1], [2, 3], [4, 3]]
    m4_1c = [3, 3, 5, 3, 5, 0, 0]
    for trial in range(150):
        W_size = 16
        nw_sets = [set() for _ in range(7)]
        x_sets = [set() for _ in range(7)]
        if trial < 75:
            nw_sets[0] = {0} | rand_subset(rng, range(1, 8), rng.randint(2, 7))
            rem0 = [w for w in range(1, W_size) if w not in nw_sets[0]]
            nw_sets[2] = {0} | rand_subset(rng, rem0, rng.randint(4, min(8, len(rem0))))
            nw_sets[1] = {0} | rand_subset(rng, range(1, 9), rng.randint(2, 8))
            rem1 = [w for w in range(1, W_size) if w not in nw_sets[1]]
            nw_sets[3] = {0} | rand_subset(rng, rem1, rng.randint(2, min(8, len(rem1))))
            nw_sets[4] = rand_subset(rng, range(W_size), rng.randint(5, 9))
        else:
            for u in range(5):
                nw_sets[u] = rand_subset(rng, range(W_size), rng.randint(m4_1c[u], 9))
        for u in range(5):
            x_sets[u] = rand_subset(rng, nw_sets[u], m4_1c[u])
        check_concrete("P4_Edge", p4e_gu1, [9] * 7, m4_1c, nw_sets, x_sets, W_size)

    tot_tested = sum(s["tested"] for s in stats.values())
    tot_failed = sum(s["failed"] for s in stats.values())
    for rule, s in sorted(stats.items()):
        print(f"  Rule {rule:10s}: tested={s['tested']:5d}, real C8 found={s['c8_found']:5d}, failures={s['failed']}")
    print(f"Part A TOTAL: tested={tot_tested}, real C8 found={tot_tested - tot_failed}, failures={tot_failed}")
    return {k: dict(v) for k, v in stats.items()}


# ===========================================================================
# PART B: Randomized Ground-Truth Test on Real C8-free Graphs (Delta <= 9)
# ===========================================================================

def has_c8_with_edge(n, adj_mask, u, v):
    """Fast check whether adding edge (u, v) creates a C8 (i.e. a 7-edge / 8-vertex path from u to v)."""
    # DFS from u to v of depth 8 vertices
    stack = [(u, 1 << u, 1)]
    while stack:
        x, vis, d = stack.pop()
        if d == 7:
            if (adj_mask[x] >> v) & 1:
                return True
            continue
        rem = adj_mask[x] & ~vis
        while rem:
            lsb = rem & -rem
            y = lsb.bit_length() - 1
            rem ^= lsb
            if y == v:
                continue
            stack.append((y, vis | lsb, d + 1))
    return False


def generate_real_graph(rng, gu_edges, W_size, c_in_mode="random", target_m=None):
    """Generate a real C8-free graph G with Delta <= 9, U={0..6} with exact G[U]=gu_edges,
    and a strong clique C with every C-edge meeting U."""
    n = 7 + W_size
    adj = [0] * n
    deg = [0] * n
    for a, b in gu_edges:
        adj[a] |= (1 << b)
        adj[b] |= (1 << a)
        deg[a] += 1
        deg[b] += 1
    # Check G[U] itself is C8-free (always true since |U|=7) and deg<=9
    c_edges = []
    # Optionally include a valid strong-clique subset C_in of G[U]
    if c_in_mode != "zero" and gu_edges:
        cand_in = list(gu_edges)
        rng.shuffle(cand_in)
        max_in = len(cand_in) if c_in_mode == "full" else rng.randint(0, len(cand_in))
        for a, b in cand_in:
            if len(c_edges) >= max_in:
                break
            # Check strong-cliqueness against existing C_in edges inside G[U]
            ok_sc = True
            for c_, d_ in c_edges:
                if a in (c_, d_) or b in (c_, d_):
                    continue
                if ((adj[a] >> c_) & 1) or ((adj[a] >> d_) & 1) or \
                   ((adj[b] >> c_) & 1) or ((adj[b] >> d_) & 1):
                    continue
                ok_sc = False
                break
            if ok_sc:
                c_edges.append((a, b))
    # Candidate U-W C-edges
    cands = [(u, 7 + w) for u in range(7) for w in range(W_size)]
    if target_m is not None:
        # Bias candidates toward vertices u with higher target_m[u]
        rng.shuffle(cands)
        cands.sort(key=lambda e: -(target_m[e[0]] + rng.uniform(-1.5, 1.5)))
    else:
        rng.shuffle(cands)

    for u, w in cands:
        if deg[u] >= 9 or deg[w] >= 9:
            continue
        # Determine minimal G-edges needed to add (u, w) to C while keeping SC!
        need_edges = []
        if not ((adj[u] >> w) & 1):
            need_edges.append((u, w))
        possible = True
        for a, b in c_edges:
            if u in (a, b) or w in (a, b):
                continue
            # Check if already joined in G (including (u,w) doesn't join u-a etc.)
            if ((adj[u] >> a) & 1) or ((adj[u] >> b) & 1) or \
               ((adj[w] >> a) & 1) or ((adj[w] >> b) & 1):
                continue
            # Need a bridge edge! Prefer W-W or U-W (NEVER add a U-U edge since G[U] is fixed!)
            opts = []
            for p, q in ((u, a), (u, b), (w, a), (w, b)):
                if p < 7 and q < 7:
                    continue  # do not modify G[U]!
                if deg[p] < 9 and deg[q] < 9:
                    opts.append((p, q))
            if not opts:
                possible = False
                break
            # Pick a random valid bridge edge (prefer W-W when available to avoid filling U caps, or random)
            pick = rng.choice(opts)
            p, q = (pick[0], pick[1]) if pick[0] < pick[1] else (pick[1], pick[0])
            if (p, q) not in need_edges and not ((adj[p] >> q) & 1):
                need_edges.append((p, q))
        if not possible:
            continue
        # Check degree bounds with all need_edges
        d_inc = collections.Counter()
        for p, q in need_edges:
            d_inc[p] += 1
            d_inc[q] += 1
        if any(deg[v] + inc > 9 for v, inc in d_inc.items()):
            continue
        # Tentatively add need_edges and check C8-freeness incrementally
        added = []
        ok = True
        for p, q in need_edges:
            if has_c8_with_edge(n, adj, p, q):
                ok = False
                break
            adj[p] |= (1 << q)
            adj[q] |= (1 << p)
            deg[p] += 1
            deg[q] += 1
            added.append((p, q))
        if ok:
            c_edges.append((u, w))
        else:
            for p, q in added:
                adj[p] ^= (1 << q)
                adj[q] ^= (1 << p)
                deg[p] -= 1
                deg[q] -= 1

    # Optionally add some random non-C U-W and W-W edges (keeping Delta <= 9 and C8-free)
    extra_tries = rng.randint(0, 15)
    for _ in range(extra_tries):
        p = rng.randrange(n)
        q = rng.randrange(n)
        if p == q or (p < 7 and q < 7):
            continue
        if (adj[p] >> q) & 1:
            continue
        if deg[p] >= 9 or deg[q] >= 9:
            continue
        if not has_c8_with_edge(n, adj, p, q):
            adj[p] |= (1 << q)
            adj[q] |= (1 << p)
            deg[p] += 1
            deg[q] += 1

    return n, adj, c_edges


def run_part_b(rng):
    print("\n=== Part B: Randomized Ground-Truth Test on Real C8-free Graphs (Delta <= 9) ===")
    with open(ORBITS141_PATH) as f:
        orbits141 = json.load(f)
    g0 = [o for o in orbits141 if o["g"] == 0]
    # Deduplicate by F_id
    by_F = {}
    for o in g0:
        by_F.setdefault(o["F_id"], []).append(o)

    tested = 0
    wrong = 0
    sharp_hits = 0
    sharp_by_rule = collections.Counter()
    sharp_any_by_rule = collections.Counter()
    max_sum_n = 0
    max_tot_c = 0
    family_counts = collections.Counter()

    def check_real_graph(fam_name, n, adj, c_edges):
        nonlocal tested, wrong, sharp_hits, max_sum_n, max_tot_c
        # Independent ground-truth verification of all assumptions!
        assert all(adj[v].bit_count() <= 9 for v in range(n)), "Delta > 9!"
        assert find_c8(n, adj) is None, "Generated graph is NOT C8-free!"
        assert is_strong_clique(n, adj, c_edges), "Generated C is NOT a strong clique!"
        assert all(a < 7 or b < 7 for a, b in c_edges), "C-edge does not meet U!"

        gu_edges = [[a, b] for a in range(7) for b in range(a + 1, 7) if (adj[a] >> b) & 1]
        cap = [9 - sum(1 for b in range(7) if (adj[a] >> b) & 1) for a in range(7)]
        n_vec = [0] * 7
        c_in = 0
        for a, b in c_edges:
            if a < 7 and b < 7:
                c_in += 1
            elif a < 7:
                n_vec[a] += 1
            else:
                n_vec[b] += 1
        assert all(n_vec[u] <= cap[u] for u in range(7))

        tested += 1
        family_counts[fam_name] += 1
        if sum(n_vec) > max_sum_n:
            max_sum_n = sum(n_vec)
        if len(c_edges) > max_tot_c:
            max_tot_c = len(c_edges)

        # Test EVERY Gate 0A rule individually!
        adjU = build_adj(gu_edges)
        c_b, r_b, src_b = sl_and_tp_bounds(n_vec, cap, adjU)
        for rname, fn in RULE_SEARCHERS:
            cert = fn(n_vec, cap, adjU, c_b, r_b, src_b)
            if cert is not None:
                wrong += 1
                raise AssertionError(
                    f"GROUND-TRUTH FALSE REFUTATION by {rname}! fam={fam_name}, "
                    f"gu={gu_edges}, cap={cap}, n={n_vec}, c_in={c_in}, cert={cert}"
                )

        # Boundary sharpness probe: does incrementing ONE coordinate n_u -> n_u + 1 trigger any rule?
        rules_hit_this = set()
        for u in range(7):
            if n_vec[u] + 1 <= cap[u]:
                n2 = list(n_vec)
                n2[u] += 1
                c2, r2, s2 = sl_and_tp_bounds(n2, cap, adjU)
                for rname, fn in RULE_SEARCHERS:
                    if rname not in rules_hit_this and fn(n2, cap, adjU, c2, r2, s2) is not None:
                        rules_hit_this.add(rname)
        if rules_hit_this:
            sharp_hits += 1
            for rname in rules_hit_this:
                sharp_any_by_rule[rname] += 1
            # Also record first rule in canonical order
            for rname, _ in RULE_SEARCHERS:
                if rname in rules_hit_this:
                    sharp_by_rule[rname] += 1
                    break

    # Family 1: Pure random G[U] + random |W| in [4..16] (2,000 graphs)
    for i in range(2000):
        p = rng.uniform(0.15, 0.75)
        gu = [[a, b] for a in range(7) for b in range(a + 1, 7) if rng.random() < p]
        W_size = rng.randint(4, 16)
        cmode = rng.choice(["zero", "random", "full"])
        n, adj, c_edges = generate_real_graph(rng, gu, W_size, c_in_mode=cmode)
        check_real_graph("random_GU", n, adj, c_edges)

    # Family 2: Targeted saturation on ALL 50 F-classes of orbits141.json (60 graphs each = 3,000 graphs)
    for F_id, olist in sorted(by_F.items()):
        for trial in range(60):
            o = rng.choice(olist)
            W_size = rng.randint(6, 15)
            cmode = "zero" if trial < 30 else ("full" if trial < 50 else "random")
            n, adj, c_edges = generate_real_graph(rng, o["GU_edges"], W_size, c_in_mode=cmode, target_m=o["m"])
            check_real_graph("targeted_50F", n, adj, c_edges)

    # Family 3: Structured extremal / near-extremal real graphs (1,001 graphs total)
    # 3a) Hairy K7 (exact |C| = 42, n = [3]*7)
    k7_edges = [[a, b] for a in range(7) for b in range(a + 1, 7)]
    n = 7 + 21
    adj = [0] * n
    c_edges = []
    for a, b in k7_edges:
        adj[a] |= (1 << b); adj[b] |= (1 << a); c_edges.append((a, b))
    for u in range(7):
        for k in range(3):
            w = 7 + 3 * u + k
            adj[u] |= (1 << w); adj[w] |= (1 << u); c_edges.append((u, w))
    check_real_graph("structured_extremal", n, adj, c_edges)

    # 3b) K_{3,9} + random G[{3,4,5,6}] + greedy U-W C-edges (500 graphs)
    for trial in range(500):
        W_size = rng.randint(9, 14)
        n = 7 + W_size
        adj = [0] * n
        deg = [0] * n
        c_edges = []
        for u in (0, 1, 2):
            for w in range(7, 16):
                adj[u] |= (1 << w); adj[w] |= (1 << u)
                deg[u] += 1; deg[w] += 1
                c_edges.append((u, w))
        for a, b in itertools.combinations([3, 4, 5, 6], 2):
            if rng.random() < 0.6:
                adj[a] |= (1 << b); adj[b] |= (1 << a); deg[a] += 1; deg[b] += 1
        cands = [(u, 7 + w) for u in (3, 4, 5, 6) for w in range(W_size)]
        rng.shuffle(cands)
        for u, w in cands:
            if deg[u] >= 9 or deg[w] >= 9 or ((adj[u] >> w) & 1):
                continue
            ok = True
            need = [(u, w)]
            for a, b in c_edges:
                if u in (a, b) or w in (a, b):
                    continue
                if ((adj[u] >> a) & 1) or ((adj[u] >> b) & 1) or ((adj[w] >> a) & 1) or ((adj[w] >> b) & 1):
                    continue
                if b >= 7 and not ((adj[w] >> b) & 1) and deg[w] < 9 and deg[b] < 9:
                    e = (w, b) if w < b else (b, w)
                    if e not in need:
                        need.append(e)
                else:
                    ok = False
                    break
            if not ok:
                continue
            d_inc = collections.Counter()
            for p, q in need:
                d_inc[p] += 1; d_inc[q] += 1
            if any(deg[v] + inc > 9 for v, inc in d_inc.items()):
                continue
            added = []
            for p, q in need:
                if has_c8_with_edge(n, adj, p, q):
                    ok = False; break
                adj[p] |= (1 << q); adj[q] |= (1 << p); deg[p] += 1; deg[q] += 1
                added.append((p, q))
            if ok:
                c_edges.append((u, w))
            else:
                for p, q in added:
                    adj[p] ^= (1 << q); adj[q] ^= (1 << p); deg[p] -= 1; deg[q] -= 1
        check_real_graph("structured_extremal", n, adj, c_edges)

    # 3c) Shared-hub W0 + random 50-F-class saturation (500 graphs: forces high-n near P5/P5P4/K13P/P3W/P4_Edge boundaries!)
    all_F_list = sorted(by_F.values(), key=lambda ol: ol[0]["F_id"])
    for trial in range(500):
        o = rng.choice(all_F_list[trial % len(all_F_list)])
        gu = o["GU_edges"]
        W_size = rng.randint(8, 16)
        n = 7 + W_size
        adj = [0] * n
        deg = [0] * n
        for a, b in gu:
            adj[a] |= (1 << b); adj[b] |= (1 << a); deg[a] += 1; deg[b] += 1
        c_edges = []
        # Seed 1 or 2 universal hub vertices in W connected to a random subset (size 4..7) of U!
        n_hubs = rng.choice([1, 2])
        for h in range(n_hubs):
            wh = 7 + h
            sub_u = rng.sample(range(7), rng.randint(4, 7))
            for u in sub_u:
                if deg[u] < 9 and deg[wh] < 9 and not has_c8_with_edge(n, adj, u, wh):
                    adj[u] |= (1 << wh); adj[wh] |= (1 << u); deg[u] += 1; deg[wh] += 1
                    # Check SC with existing c_edges
                    ok_sc = True
                    for a, b in c_edges:
                        if u in (a, b) or wh in (a, b): continue
                        if ((adj[u] >> a) & 1) or ((adj[u] >> b) & 1) or ((adj[wh] >> a) & 1) or ((adj[wh] >> b) & 1):
                            continue
                        ok_sc = False; break
                    if ok_sc:
                        c_edges.append((u, wh))
        # Greedily add more U-W C-edges
        cands = [(u, 7 + w) for u in range(7) for w in range(W_size) if not ((adj[u] >> (7 + w)) & 1)]
        rng.shuffle(cands)
        cands.sort(key=lambda e: -(o["m"][e[0]] + rng.uniform(-1.0, 1.0)))
        for u, w in cands:
            if deg[u] >= 9 or deg[w] >= 9:
                continue
            need = [(u, w)]
            ok = True
            for a, b in c_edges:
                if u in (a, b) or w in (a, b): continue
                if ((adj[u] >> a) & 1) or ((adj[u] >> b) & 1) or ((adj[w] >> a) & 1) or ((adj[w] >> b) & 1):
                    continue
                opts = []
                for p, q in ((u, a), (u, b), (w, a), (w, b)):
                    if p < 7 and q < 7: continue
                    if deg[p] < 9 and deg[q] < 9: opts.append((p, q))
                if not opts: ok = False; break
                pick = rng.choice(opts)
                p, q = (pick[0], pick[1]) if pick[0] < pick[1] else (pick[1], pick[0])
                if (p, q) not in need and not ((adj[p] >> q) & 1):
                    need.append((p, q))
            if not ok: continue
            d_inc = collections.Counter()
            for p, q in need: d_inc[p] += 1; d_inc[q] += 1
            if any(deg[v] + inc > 9 for v, inc in d_inc.items()): continue
            added = []
            for p, q in need:
                if has_c8_with_edge(n, adj, p, q): ok = False; break
                adj[p] |= (1 << q); adj[q] |= (1 << p); deg[p] += 1; deg[q] += 1
                added.append((p, q))
            if ok:
                c_edges.append((u, w))
            else:
                for p, q in added:
                    adj[p] ^= (1 << q); adj[q] ^= (1 << p); deg[p] -= 1; deg[q] -= 1
        check_real_graph("shared_hub_50F", n, adj, c_edges)

    print(f"Part B TOTAL: tested={tested} real C8-free Delta<=9 graphs, false refutations={wrong}")
    print(f"  By family: {dict(family_counts)}")
    print(f"  Max sum(n) observed: {max_sum_n}, max |C| observed: {max_tot_c}")
    print(f"  Boundary sharpness (n + e_i closed by Gate 0A rules): {sharp_hits}/{tested}")
    print(f"    Independent rule hits on n + e_i: {dict(sharp_any_by_rule)}")
    return {
        "tested": tested,
        "false_refutations": wrong,
        "by_family": dict(family_counts),
        "max_sum_n": max_sum_n,
        "max_tot_c": max_tot_c,
        "sharp_hits": sharp_hits,
        "sharp_any_by_rule": dict(sharp_any_by_rule),
    }


def main():
    t0 = time.time()
    rng = random.Random(20261203)
    part_a = run_part_a(rng)
    part_b = run_part_b(rng)
    dt = time.time() - t0
    print(f"\nAll self-tests completed cleanly in {dt:.2f}s (0 failures).")
    out = {
        "_label": "Neon gate-0A work, not a proof; native review pending",
        "part_a_pattern_to_c8": part_a,
        "part_b_ground_truth": part_b,
        "elapsed_sec": round(dt, 2),
    }
    raw = json.dumps(out, indent=2)
    lines = raw.splitlines()
    text = "{" + lines[1].strip() + "\n" + "\n".join(lines[2:]) + "\n"
    with open("/tmp/k4d9_0a/selftest_results.json", "w") as f:
        f.write(text)


if __name__ == "__main__":
    main()
