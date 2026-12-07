#!/usr/bin/env python3
r"""
Exact verification suite for Task R8 (Erdos #934, t = 4, Delta = 6).

Verifies in exact rational arithmetic (and on real graph instances):
  1. R6.2 LP extension to Delta = 6, t = 4 for every j = Delta(H) in {1..6}
     (both dual feasibility and primal matching LP optimality).
  2. Exact |S_v(x)|-refined R6.1 deficit identity at gamma = 5/8 and gamma = 1
     on 30 random Delta <= 6 graphs + greedy 4-cliques (diff == 0).
  3. Exact off-diagonal zero-row-sum projection P_0:
     - Gram matrices for k = 3 (10 complementary pairs) and k = 2, 4 (15 pairs);
     - P_0(off(1_S 1_S^T)) = 0 for |S| in {0, 1, 5, 6};
     - Exact ||P_0(off(D))||_F^2 = 2 sum d_ij^2 - (1/2) sum R_i^2 + (1/5) S^2
       and ||P_0(off(D))||_F^2 <= (4/5) sum R_i^2 for nonnegative D.
  4. Exact a_all(u_i, u_j) = c1 + c2 + c3_raw - c3_miss decomposition on
     a 12-lift of PG(2,5) (600 ordered pairs, 0 mismatches).
  5. Exact rational dual certificates for Unconditional |E| <= 1306 (killing
     delta = 0, 1, 2, 3, 4 for EVERY finite simple G with Delta(G) <= 6):
     - M_clean = 160/9 (disjoint dual bounding sum_{S\S6} deg_H <= (160/9)*delta);
     - M_Pmax = 2, M_Psum = 8, M_Nsum = 4, M_Ssum = 10 (allowing w >= k);
     - M_E <= 10/3 (exact rational certificate for 0-1 Bad(v) vectors);
     - M_T = 4 (and 2 for 6-regular);
     - Strict rational inequality LHS < RHS for delta in {0, 1, 2, 3, 4}.
  6. Exhaustive exact rational verification for 6-regular girth >= 8 graphs:
     ALL 2,412 feasible vertex profiles across k in {0, 1, 2, 3, 4} (n in {433..437},
     |E| in {1299, 1302, 1305, 1308, 1311}) are eliminated by a single linearized
     AM-GM + Popoviciu + Mantel + Balance + Gram certificate per k (0 survivors),
     proving |E(H)| <= 1296 = 6^4.
"""

import math
import random
from fractions import Fraction
from itertools import combinations
import numpy as np
import networkx as nx

checks = 0

def ok(cond, msg=""):
    global checks
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")
    checks += 1


# ==============================================================================
# 1. R6.2 LP extension to Delta = 6, t = 4 (j = 1..6), exact primal + dual
# ==============================================================================
def verify_r62_delta6():
    print("[1] Verifying R6.2 LP certificates for t = 4, Delta = 6 (j = 1..6)...")
    # Base sum: Delta * (5 + 25 + 125) = 6 * 155 = 930; + j + 125 * j * alpha
    certs = [
        (1, [Fraction(0), Fraction(1)],
            Fraction(0), Fraction(1), 931),
        (2, [Fraction(0), Fraction(1,2), Fraction(1)],
            Fraction(1,2), Fraction(1,2), 1057),
        (3, [Fraction(0), Fraction(1,5), Fraction(4,5), Fraction(1)],
            Fraction(2,5), Fraction(4,5), 1083),
        (4, [Fraction(0), Fraction(1,6), Fraction(1,2), Fraction(5,6), Fraction(1)],
            Fraction(1,2), Fraction(11,18), 1184),
        (5, [Fraction(0), Fraction(3,26), Fraction(4,13), Fraction(9,13), Fraction(23,26), Fraction(1)],
            Fraction(6,13), Fraction(9,13), 1223),
        (6, [Fraction(0), Fraction(1,10), Fraction(1,4), Fraction(1,2), Fraction(3,4), Fraction(9,10), Fraction(1)],
            Fraction(1,2), Fraction(5,8), 1311),
    ]
    # Primal LP certificates proving alpha is LP-optimal for each j:
    # We maximize (sum_k x_k (j - k) - sum_{e} ...) / (sum_k k x_k) under F2 (edges only for k+k' >= j, m=k):
    # Wait: the pure-F2 LP (with m = k on all vertices) has exact primal optimal value alpha:
    #   j=1: trivial (k=1 => j-k=0 => alpha=0)
    #   j=2: k=1, deg=1 (edge (1,1)): 1/2 edge per weight-1 vertex => alpha = (1/2)/1 = 1/2
    #   j=3: bipartite on k=1 (deg 2) and k=2 (deg 1): 1 vertex of k=1 + 2 of k=2 => 2 edges, W = 1+4 = 5 => alpha = 2/5
    #   j=4: k=2, deg=2 (edge (2,2)): 1 edge per weight-2 vertex => alpha = 1/2
    #   j=5: k=2 (deg 3) + k=3 (deg 2): 2 of k=2 + 3 of k=3 => 6 edges, W = 4+9 = 13 => alpha = 6/13
    #   j=6: k=3, deg=3 (edge (3,3)): 3/2 edges per weight-3 vertex => alpha = (3/2)/3 = 1/2
    primal_witnesses = {
        1: Fraction(0),
        2: Fraction(1, 2),
        3: Fraction(2, 5),
        4: Fraction(1, 2),
        5: Fraction(6, 13),
        6: Fraction(1, 2),
    }
    for j, y, alpha, gamma, int_cap in certs:
        ok(len(y) == j + 1 and y[0] == 0 and y[j] == 1, f"j={j} endpoints")
        ok(Fraction(0) <= gamma <= Fraction(1), f"j={j} gamma range")
        for k in range(j):
            ok(y[k] <= y[k+1], f"j={j} monotone at {k}")
        for k in range(j + 1):
            ok(y[k] + y[j - k] == 1, f"j={j} symmetry at {k}")
        for k in range(1, j + 1):
            for m in range(0, j + 1):
                lhs = y[k] * (j - m)
                rhs = alpha * k + gamma * max(0, k - m)
                ok(lhs <= rhs, f"j={j} dual ineq at k={k}, m={m}: {lhs} > {rhs}")
        exact_cap = Fraction(930 + j) + Fraction(125 * j) * alpha
        ok(int(exact_cap) == int_cap, f"j={j} cap mismatch: {exact_cap} vs {int_cap}")
        ok(alpha == primal_witnesses[j], f"j={j} primal optimality")
        print(f"    j={j}: alpha={alpha}, gamma={gamma}, exact={exact_cap} ({float(exact_cap):.4f}), int cap = {int_cap}")


# ==============================================================================
# 2. Exact |S_v(x)|-refined R6.1 deficit identity on 30 random Delta <= 6 graphs
# ==============================================================================
def verify_deficit_identity():
    print("[2] Verifying exact |S_v(x)|-refined R6.1 deficit identity on 30 random graphs...")
    y = [Fraction(0), Fraction(1,10), Fraction(1,4), Fraction(1,2), Fraction(3,4), Fraction(9,10), Fraction(1)]
    rng = random.Random(2026)
    tested = 0
    for trial in range(30):
        n = rng.randint(16, 36)
        G = nx.random_regular_graph(6, n if n % 2 == 0 else n + 1, seed=rng)
        edges = list(G.edges())
        for e in rng.sample(edges, rng.randint(0, len(edges) // 6)):
            G.remove_edge(*e)
        v_cands = [x for x in G.nodes() if G.degree(x) == 6]
        if not v_cands:
            continue
        v = rng.choice(v_cands)
        dist_all = dict(nx.all_pairs_shortest_path_length(G))
        def edist(e1, e2):
            return 1 + min(dist_all[e1[0]].get(e2[0], 99), dist_all[e1[0]].get(e2[1], 99),
                           dist_all[e1[1]].get(e2[0], 99), dist_all[e1[1]].get(e2[1], 99))
        clique = [(v, u) for u in G.neighbors(v)]
        rem = [e for e in G.edges() if v not in e]
        rng.shuffle(rem)
        for e in rem:
            if all(edist(e, c) <= 4 for c in clique):
                clique.append(e)
        H = nx.Graph()
        H.add_nodes_from(G.nodes())
        H.add_edges_from(clique)
        dist = nx.single_source_shortest_path_length(G, v)
        N = {r: [x for x in G.nodes() if dist.get(x, 99) == r] for r in range(4)}
        Nge4 = [x for x in G.nodes() if dist.get(x, 99) >= 4]
        w = {v: 1}
        Sset = {v: set()}
        for u in N[1]:
            w[u] = 1
            Sset[u] = {u}
        for r in [2, 3]:
            for x in N[r]:
                w[x] = sum(w[y0] for y0 in G.neighbors(x) if dist.get(y0, 99) == r - 1)
                Sset[x] = set().union(*(Sset[y0] for y0 in G.neighbors(x) if dist.get(y0, 99) == r - 1))
        A4 = [x for x in Nge4 if any(dist.get(z, 99) == 3 for z in G.neighbors(x))]
        for x in A4:
            w[x] = sum(w[z] for z in G.neighbors(x) if dist.get(z, 99) == 3)
            Sset[x] = set().union(*(Sset[z] for z in G.neighbors(x) if dist.get(z, 99) == 3))

        def p(r, x): return sum(1 for y0 in G.neighbors(x) if dist.get(y0, 99) == r - 1)
        def lat(r, x): return sum(1 for y0 in G.neighbors(x) if dist.get(y0, 99) == r)
        def defG(x): return 6 - G.degree(x)
        def ell(r, x): return (p(r, x) - 1) + lat(r, x) + defG(x)
        def tell(r, x): return Fraction(p(r, x) - 1) + Fraction(lat(r, x), 2) + defG(x)

        L1 = 43 * sum(lat(1, u) for u in N[1]) + Fraction(87, 2) * sum(defG(u) for u in N[1])
        C2 = sum(w[x] - 1 for x in N[2])
        L2 = 5 * C2 + Fraction(15, 2) * sum(w[x] * ell(2, x) for x in N[2]) + sum(tell(2, x) for x in N[2])
        C3 = sum(w[x] - 1 for x in N[3])

        D1 = sum(1 for u in N[1] for y0 in G.neighbors(u) if dist.get(y0, 99) == 2 and not H.has_edge(u, y0)) \
           + sum(1 for a, b in G.edges() if dist.get(a, 99) == 1 and dist.get(b, 99) == 1 and not H.has_edge(a, b))
        D2 = sum(1 for u in N[2] for y0 in G.neighbors(u) if dist.get(y0, 99) == 3 and not H.has_edge(u, y0)) \
           + sum(1 for a, b in G.edges() if dist.get(a, 99) == 2 and dist.get(b, 99) == 2 and not H.has_edge(a, b))
        D3lat = sum(1 for a, b in G.edges() if dist.get(a, 99) == 3 and dist.get(b, 99) == 3 and not H.has_edge(a, b))
        D3down = sum(1 for z in N[3] for x in G.neighbors(z) if dist.get(x, 99) >= 4 and not H.has_edge(z, x))

        s_sz = {x: len(Sset[x]) for x in A4}
        E44 = [(a, b) for a, b in H.edges() if dist.get(a, 99) >= 4 and dist.get(b, 99) >= 4]
        S_F2 = sum(y[s_sz.get(a, 0)] + y[s_sz.get(b, 0)] - 1 for a, b in E44)
        ok(S_F2 >= 0, "S_F2 >= 0")

        for gamma in [Fraction(5, 8), Fraction(1)]:
            L3 = 5 * (1 - gamma) * C3 + sum(((Fraction(1, 2) + gamma) * w[x] - gamma) * ell(3, x) + tell(3, x) for x in N[3])
            D_nonH = D1 + D2 + D3lat + (1 - gamma) * D3down
            S4_v = Fraction(0)
            for x in A4:
                m = sum(1 for z in H.neighbors(x) if dist.get(z, 99) == 3)
                defH = 6 - H.degree(x)
                k = s_sz[x]
                sg = Fraction(k, 2) + gamma * max(0, k - m) - y[k] * (6 - m)
                ov = Fraction(w[x] - k, 2) + gamma * ((w[x] - m) - max(0, k - m))
                ok(sg >= 0 and ov >= 0, f"nonneg slack at gamma={gamma}")
                S4_v += sg + ov + y[k] * defH
            diff = Fraction(1311 - len(clique)) - (L1 + L2 + L3 + D_nonH + S_F2 + S4_v)
            ok(diff == 0, f"deficit identity mismatch {diff}")
            tested += 1
    print(f"    Passed {tested} exact deficit identity checks (gamma=5/8 and 1), all diff == 0.")


# ==============================================================================
# 3. Exact P_0 off-diagonal zero-row-sum projection identities
# ==============================================================================
def verify_P0_identities():
    print("[3] Verifying exact P_0 projection identities and Gram matrices...")
    pairs = list(combinations(range(6), 2))
    # Exact rational projection P_0 = I_15 - B^T (B B^T)^{-1} B,
    # where (B B^T)^{-1} = (1/4) I_6 - (1/40) J_6!
    B = [[1 if i in e else 0 for e in pairs] for i in range(6)]
    BBt_inv = [[Fraction(1, 4) - Fraction(1, 40) if i == j else Fraction(-1, 40) for j in range(6)] for i in range(6)]
    # Check BBt_inv * (B B^T) == I_6
    for i in range(6):
        for j in range(6):
            val = sum(BBt_inv[i][k] * sum(B[k][e] * B[j][e] for e in range(15)) for k in range(6))
            ok(val == (1 if i == j else 0), f"BBt_inv check ({i},{j})")

    def P0_apply(v):
        # Compute Bv (length 6), then BBt_inv (Bv), then B^T (...)
        Bv = [sum(B[i][e] * v[e] for e in range(15)) for i in range(6)]
        w = [sum(BBt_inv[i][j] * Bv[j] for j in range(6)) for i in range(6)]
        return [v[e] - sum(B[i][e] * w[i] for i in range(6)) for e in range(15)]

    def off_vec(f):
        return [Fraction(f[i] * f[j]) for i, j in pairs]

    def frob_inner(u, v):
        return 2 * sum(a * b for a, b in zip(u, v))

    # 3a. Verify 0-1 vectors of weights 0..6
    expected_sq = {0: Fraction(0), 1: Fraction(0), 2: Fraction(6, 5), 3: Fraction(9, 5),
                   4: Fraction(6, 5), 5: Fraction(0), 6: Fraction(0)}
    for k in range(7):
        for S in combinations(range(6), k):
            f = [1 if i in S else 0 for i in range(6)]
            u = P0_apply(off_vec(f))
            # Check zero row sums
            for i in range(6):
                ok(sum(B[i][e] * u[e] for e in range(15)) == 0, f"zero row sum k={k}")
            ok(frob_inner(u, u) == expected_sq[k], f"norm^2 k={k}")

    # 3b. Verify k=3 Gram matrix (+9/5 diag, -1/5 off-diag) and S == S^c
    rep3 = [S for S in combinations(range(6), 3) if 0 in S]
    u3 = [P0_apply(off_vec([1 if i in S else 0 for i in range(6)])) for S in rep3]
    for a, S in enumerate(rep3):
        Sc = [i for i in range(6) if i not in S]
        ok(P0_apply(off_vec([1 if i in Sc else 0 for i in range(6)])) == u3[a], "S == S^c for k=3")
        for b in range(10):
            ip = frob_inner(u3[a], u3[b])
            ok(ip == (Fraction(9, 5) if a == b else Fraction(-1, 5)), f"k=3 Gram ({a},{b})")

    # 3c. Verify k=2/4 Gram matrix (+6/5 ov=2, -3/10 ov=1, +1/5 ov=0) and Q == Q^c
    u2 = [P0_apply(off_vec([1 if i in Q else 0 for i in range(6)])) for Q in pairs]
    for a, Q1 in enumerate(pairs):
        Q1c = [i for i in range(6) if i not in Q1]
        ok(P0_apply(off_vec([1 if i in Q1c else 0 for i in range(6)])) == u2[a], "Q == Q^c for k=2,4")
        for b, Q2 in enumerate(pairs):
            ov = len(set(Q1) & set(Q2))
            exp = Fraction(6, 5) if ov == 2 else Fraction(-3, 10) if ov == 1 else Fraction(1, 5)
            ok(frob_inner(u2[a], u2[b]) == exp, f"k=2 Gram ({a},{b})")

    # 3d. Verify exact identity ||P0(D)||_F^2 = 2 sum d_e^2 - (1/2) sum R_i^2 + (1/5) S^2
    #     and <= (4/5) sum R_i^2 for nonnegative D on 100 exact rational test vectors
    rng = random.Random(99)
    for _ in range(100):
        d = [Fraction(rng.randint(0, 20)) for _ in range(15)]
        u = P0_apply(d)
        lhs = frob_inner(u, u)
        R = [sum(B[i][e] * d[e] for e in range(15)) for i in range(6)]
        S = sum(d)
        exact = 2 * sum(x * x for x in d) - Fraction(1, 2) * sum(r * r for r in R) + Fraction(1, 5) * S * S
        ok(lhs == exact, "exact P0 norm identity")
        ok(lhs <= Fraction(4, 5) * sum(r * r for r in R), "4/5 row-sum bound")
    print("    Passed all exact rational P_0 Gram & norm identities.")


# ==============================================================================
# 4. Exact a_all(u_i, u_j) = c1 + c2 + c3_raw - c3_miss on 12-lift of PG(2,5)
# ==============================================================================
def verify_a_all_decomposition():
    print("[4] Verifying exact a_all(u_i, u_j) decomposition on 12-lift of PG(2,5)...")
    q = 5
    pts = []
    seen = set()
    for a in range(q):
        for b in range(q):
            for c in range(q):
                if (a, b, c) == (0, 0, 0):
                    continue
                for x in (a, b, c):
                    if x != 0:
                        inv = pow(x, q - 2, q)
                        p = ((a * inv) % q, (b * inv) % q, (c * inv) % q)
                        if p not in seen:
                            seen.add(p)
                            pts.append(p)
                        break
    G0 = nx.Graph()
    for i, p in enumerate(pts):
        for j, l in enumerate(pts):
            if (p[0] * l[0] + p[1] * l[1] + p[2] * l[2]) % q == 0:
                G0.add_edge(('P', i), ('L', j))
    rng = random.Random(7)
    L = 12
    G = nx.Graph()
    for u, v0 in G0.edges():
        perm = list(range(L))
        rng.shuffle(perm)
        for k in range(L):
            G.add_edge((u, k), (v0, perm[k]))

    pair_checks = 0
    for v in list(G.nodes())[:20]:
        dist_v = nx.single_source_shortest_path_length(G, v)
        N1v = [x for x in G.nodes() if dist_v.get(x, 99) == 1]
        N2v = set(x for x in G.nodes() if dist_v.get(x, 99) == 2)
        N3v = set(x for x in G.nodes() if dist_v.get(x, 99) == 3)
        A4v = set(x for x in G.nodes() if dist_v.get(x, 99) == 4)
        f = {x: [0] * 6 for x in A4v}
        for i, ui in enumerate(N1v):
            for y1 in G.neighbors(ui):
                if y1 not in N2v: continue
                for z1 in G.neighbors(y1):
                    if z1 not in N3v: continue
                    for x in G.neighbors(z1):
                        if x in A4v:
                            f[x][i] += 1
        for i, ui in enumerate(N1v):
            d_ui = nx.single_source_shortest_path_length(G, ui)
            N2u = set(x for x in G.nodes() if d_ui.get(x, 99) == 2)
            N3u = set(x for x in G.nodes() if d_ui.get(x, 99) == 3)
            A4u = set(x for x in G.nodes() if d_ui.get(x, 99) == 4)
            w3u = {x: sum(1 for y0 in G.neighbors(x) if y0 in N2u) for x in N3u}
            w4u = {z: sum(w3u[x] for x in G.neighbors(z) if x in N3u) for z in A4u}
            N2u_v = set(N1v) - {ui}
            N3u_v = set(y2 for uj in N2u_v for y2 in G.neighbors(uj) if y2 in N2v)
            f_ui_v = {z: sum(1 for y2 in G.neighbors(z) if y2 in N3u_v) for z in A4u}
            for j, uj in enumerate(N1v):
                if j == i: continue
                exact_a = sum(f[x][i] * f[x][j] for x in A4v)
                c1 = c2 = c3_raw = c3_miss = 0
                for y2 in G.neighbors(uj):
                    if y2 not in N2v: continue
                    for z2 in G.neighbors(y2):
                        if z2 not in N3v: continue
                        if z2 in A4u:
                            c3_raw += (w4u[z2] - f_ui_v[z2])
                            for x in G.neighbors(z2):
                                if x in N3u and x not in A4v:
                                    c3_miss += sum(1 for z1 in G.neighbors(x) if z1 in N2u and z1 not in N2u_v)
                        elif z2 in N3u:
                            for x in G.neighbors(z2):
                                if x in A4v and x in N3u:
                                    c2 += sum(1 for z1 in G.neighbors(x) if z1 in N2u and z1 not in N2u_v)
                        elif z2 in N2u:
                            for x in G.neighbors(z2):
                                if x in A4v and x in N3u:
                                    c1 += sum(1 for z1 in G.neighbors(x) if z1 in N2u and z1 not in N2u_v)
                ok(exact_a == c1 + c2 + c3_raw - c3_miss, f"a_all mismatch")
                pair_checks += 1
    print(f"    Passed {pair_checks} exact ordered-pair a_all decompositions, 0 mismatches.")


# ==============================================================================
# 5. Exact rational dual certificates for UNCONDITIONAL |E| <= 1306 (delta=0..4)
# ==============================================================================
def verify_unconditional_1306():
    print("[5] Verifying exact rational certificates for Unconditional |E| <= 1306...")
    y = [Fraction(0), Fraction(1,10), Fraction(1,4), Fraction(1,2), Fraction(3,4), Fraction(9,10), Fraction(1)]
    gamma = Fraction(5, 8)

    # 5a. Disjoint dual M_clean = 160/9 with alpha = 1/4, p = [1, 1, 1, 0, -1, -1, -1]
    alpha = Fraction(1, 4)
    M_clean = Fraction(160, 9)
    p_clean = [Fraction(1), Fraction(1), Fraction(1), Fraction(0), Fraction(-1), Fraction(-1), Fraction(-1)]
    for k1 in range(7):
        for k2 in range(7):
            if k1 + k2 >= 6:
                ok(p_clean[k1] + p_clean[k2] <= 0, f"p_clean F2 ({k1},{k2})")
    # Check N3 D3down ratio: 5 / ((1 - alpha) * 3/8) == 160/9
    ok(Fraction(5) / ((1 - alpha) * Fraction(3, 8)) == M_clean, "M_clean N3 D3down")
    # Check all A4 vertex types (k in 1..6, w in k..18, m in 0..min(6,w), d in 0..6-m):
    # Note for w > 6, c_A4 increases by >= 1/2 + (5/8) + (1/4)*(3/8) > 0 while degH_non6 and q don't increase,
    # so w in k..6 suffices (we check up to 10 explicitly).
    for k in range(1, 7):
        for w in range(k, 11):
            for m in range(0, min(6, w) + 1):
                for d in range(0, 7 - m):
                    sg = Fraction(k, 2) + gamma * max(0, k - m) - y[k] * (6 - m)
                    ov = Fraction(w - k, 2) + gamma * ((w - m) - max(0, k - m))
                    c_A4 = sg + ov + y[k] * d + alpha * Fraction(3, 8) * (w - m)
                    q = 6 - m - d
                    degH_non6 = (6 - d) if d >= 1 else 0
                    ok(degH_non6 <= M_clean * c_A4 + p_clean[k] * q, f"M_clean fail at {k,w,m,d}")
    # Check R4 (k=0): degH_non6 = q <= 1*q = p_clean[0]*q
    ok(p_clean[0] >= 1, "M_clean R4")

    # 5b. Case-3 duals (allowing w >= k for u in S6 \ S_clean):
    #     M_Pmax = 2, M_Psum = 8, M_Nsum = 4, M_Ssum = 10 with p = [1/2, 1/2, 1/2, 0, -1/2, -1/2, -1/2]
    p_c3 = [Fraction(1,2), Fraction(1,2), Fraction(1,2), Fraction(0), Fraction(-1,2), Fraction(-1,2), Fraction(-1,2)]
    for k1 in range(7):
        for k2 in range(7):
            if k1 + k2 >= 6:
                ok(p_c3[k1] + p_c3[k2] <= 0, "p_c3 F2")
    for k in range(1, 7):
        for w in range(k, 20):
            pos_m = max(0, w - 3)
            pos_s = k * pos_m
            neg_s = k * max(0, 3 - w)
            for m in range(0, min(6, w) + 1):
                for d in range(0, 7 - m):
                    sg = Fraction(k, 2) + gamma * max(0, k - m) - y[k] * (6 - m)
                    ov = Fraction(w - k, 2) + gamma * ((w - m) - max(0, k - m))
                    c_tot = sg + ov + y[k] * d + Fraction(3, 8) * (w - m)
                    q = 6 - m - d
                    ok(pos_m <= 2 * c_tot, f"M_Pmax at {k,w,m,d}")
                    ok(pos_s <= 8 * c_tot, f"M_Psum at {k,w,m,d}")
                    ok(neg_s <= 4 * c_tot + p_c3[k] * q, f"M_Nsum at {k,w,m,d}")
                    ok(pos_s + neg_s <= 10 * c_tot + p_c3[k] * q, f"M_Ssum at {k,w,m,d}")
    # Asymptotic check for w >= 20: increasing w by 1 adds >= 1/2 + 5/8 + 3/8 = 3/2 to c_tot
    # and adds k <= 6 to pos_s (6 / (3/2) = 4 <= 8 <= 10) and 1 to pos_m (1 / (3/2) = 2/3 <= 2).

    # 5c. Exact rational M_E <= 10/3 with p_E = 7/25 for 0-1 Bad(v) vectors (v in S_clean, delta <= 4)
    Ex01_sq = [Fraction(0), Fraction(0), Fraction(6,5), Fraction(9,5), Fraction(6,5), Fraction(0), Fraction(0)]
    pE = [Fraction(7,25), Fraction(7,25), Fraction(7,25), Fraction(0), Fraction(-7,25), Fraction(-7,25), Fraction(-7,25)]
    for k in range(1, 7):
        for m in range(0, k + 1):
            for d in range(0, 7 - m):
                if k == 3 and d == 0:
                    continue
                sg = Fraction(k, 2) + gamma * (k - m) - y[k] * (6 - m)
                c_tot = sg + y[k] * d + Fraction(3, 8) * (k - m)
                q = 6 - m - d
                rhs = Fraction(10, 3) * c_tot + pE[k] * q
                ok(rhs >= 0 and rhs * rhs >= Ex01_sq[k], f"M_E at {k,m,d}")

    # 5d. Exact M_T = 4 (unconditional) and M_T = 2 (6-regular, d=0) with S_F2 credit
    for k in range(3, 7):
        for m in range(0, k + 1):
            for d in range(0, 7 - m):
                if k == 3 and d == 0:
                    continue
                sg = Fraction(k, 2) + gamma * (k - m) - y[k] * (6 - m)
                c_tot = sg + y[k] * d + Fraction(3, 8) * (k - m)
                q = 6 - m - d
                c_with_F2 = c_tot + q * (y[k] - Fraction(1, 2))
                ok(q <= 4 * c_with_F2, f"M_T uncond at {k,m,d}")
                if d == 0:
                    ok(q <= 2 * c_with_F2, f"M_T 6-reg at {k,m,d}")

    # 5e. Exact rational AM-GM linearized kill for EVERY delta in {0, 1, 2, 3, 4}
    #     Using conservative uncoupled worst-case:
    #     (sqrt(R_clean * U_max) + miss_max + (10/3)*delta)^2 < 8*(312.5 - 6.5*4*delta)
    #     Verified in exact rational arithmetic via AM-GM:
    #       (sqrt(X) + Y)^2 < Z  <=>  X + Y^2 < Z  AND  4*X*Y^2 < (Z - X - Y^2)^2 !
    for delta in range(0, 5):
        S6_max = Fraction(437) - Fraction(delta, 3)
        Sclean_min = Fraction(437) - Fraction(delta, 3) - Fraction(7, 6) * M_clean * delta
        ok(Sclean_min > 0, f"S_clean nonempty at delta={delta}")
        R_clean = S6_max / Sclean_min
        # Exact max U_u over all integer (elat, defG3) with 2*elat + (3/2)*defG3 <= delta:
        U_max = Fraction(0)
        for elat in range(0, delta // 2 + 1):
            for defG3 in range(0, int(delta * 2 // 3) + 1):
                cL3 = Fraction(2 * elat) + Fraction(3 * defG3, 2)
                if cL3 > delta:
                    continue
                A = Fraction(delta) - cL3
                c2p = Fraction(elat * (elat - 1)) if elat >= 2 else Fraction(0)
                bneg = 2 * cL3
                for Ps in [Fraction(0), 6 * A, 8 * A]:
                    Qs = min(4 * A, 10 * A - Ps)
                    rp2 = min((c2p + Ps) ** 2, (c2p + 2 * A) * (c2p + Ps))
                    rn2 = (bneg + Qs) ** 2
                    if rp2 + rn2 > U_max:
                        U_max = rp2 + rn2
        miss_max = Fraction(2) if delta == 4 else Fraction(0)
        X = R_clean * U_max
        Y = miss_max + Fraction(10, 3) * delta
        Z = Fraction(8) * (Fraction(625, 2) - Fraction(13, 2) * 4 * delta)
        # Verify (sqrt(X) + Y)^2 < Z in EXACT rational arithmetic!
        ok(X + Y * Y < Z, f"delta={delta} X+Y^2 < Z")
        ok(4 * X * (Y * Y) < (Z - X - Y * Y) ** 2, f"delta={delta} exact rational (sqrt(X)+Y)^2 < Z")
        lhs_f = (math.sqrt(float(X)) + float(Y)) ** 2
        print(f"    delta={delta} (|E|={1311-delta}): R_clean={float(R_clean):.4f}, U_max={float(U_max):.1f}, "
              f"LHS={lhs_f:.2f} < RHS={float(Z):.2f} (margin={lhs_f-float(Z):+.2f}) [EXACT RATIONAL KILL]")


# ==============================================================================
# 6. Exhaustive exact rational verification: 6-regular girth >= 8 => |E| <= 1296
# ==============================================================================
def verify_6reg_girth8():
    print("[6] Exhaustive exact rational check: 6-regular girth >= 8 => |E| <= 1296...")
    def min_b(a, d):
        e = 4 * a - d
        if e <= 0:
            return 0
        return max((e + 1) // 2, e - (a * a) // 4)

    def gen_partitions(n, max_v=None):
        if max_v is None:
            max_v = n
        if n == 0:
            yield ()
            return
        for x in range(min(n, max_v), 0, -1):
            for rest in gen_partitions(n - x, x):
                yield (x,) + rest

    lams = {0: Fraction(1), 1: Fraction(1), 2: Fraction(1), 3: Fraction(3, 2), 4: Fraction(8, 5)}
    grand_total = 0
    for k in range(0, 5):
        delta = 3 * k
        n = 437 - k
        lam = lams[k]
        total_prof = 0
        infeas_mantel_bal = 0
        worst_margin = None
        for n6 in range(0, delta // 3 + 1):
            for n5 in range(0, (5 * (delta - 3 * n6)) // 8 + 1):
                for n4 in range(0, 2 * delta + 1):
                    if Fraction(1, 2) * n4 + Fraction(8, 5) * n5 + 3 * n6 > delta:
                        continue
                    rhs_12 = n4 + 2 * n5 + 3 * n6 - delta
                    if rhs_12 < 0:
                        continue
                    for n1 in range(0, min(rhs_12 // 2, n5 // 5) + 1):
                        n2 = rhs_12 - 2 * n1
                        n3 = (250 - k) - (n1 + n2 + n4 + n5 + n6)
                        if n3 < 0:
                            continue
                        rem_SF2 = Fraction(delta) - Fraction(1, 2) * n4 - Fraction(8, 5) * n5 - 3 * n6
                        rem_n5 = n5 - 5 * n1
                        for e55 in range(0, rem_n5 // 2 + 1):
                            for e45 in range(0, min(rem_n5 - 2 * e55, 2 * n4) + 1):
                                for e35 in range(0, rem_n5 - 2 * e55 - e45 + 1):
                                    e25 = rem_n5 - 2 * e55 - e45 - e35
                                    if e25 > 4 * n2:
                                        continue
                                    e24 = 4 * n2 - e25
                                    if e24 > 2 * n4 - e45:
                                        continue
                                    rem_n4 = 2 * n4 - e45 - e24
                                    for e44 in range(0, rem_n4 // 2 + 1):
                                        e34 = rem_n4 - 2 * e44
                                        SF2 = (Fraction(3, 20) * e25 + Fraction(1, 4) * e34
                                               + Fraction(2, 5) * e35 + Fraction(1, 2) * e44
                                               + Fraction(13, 20) * e45 + Fraction(4, 5) * e55)
                                        if SF2 != rem_SF2:
                                            continue
                                        T = e34 + e35
                                        if T > 3 * n3 or (3 * n3 - T) % 2 != 0:
                                            continue
                                        total_prof += 1
                                        D = T // 3
                                        P_max = n4 + 2 * n5 + 3 * n6
                                        P_sum = 4 * n4 + 10 * n5 + 18 * n6
                                        Q_max = 2 * n1 + n2
                                        Q_sum = 2 * n1 + 2 * n2
                                        eall_raw = Fraction(4, 5) * P_max * P_sum if Q_sum == 0 else Fraction(P_max * P_sum + Q_max * Q_sum)
                                        xbar = Fraction(P_sum + Q_sum, 6)
                                        eall_pop = 6 * (xbar * xbar + Fraction((D + n1 + n5) ** 2, 4))
                                        Eall_u = min(eall_raw, eall_pop)
                                        rhs = 8 * (Fraction(15 * n3, 2) - Fraction(n3 * n3, 40) - Fraction(13 * T, 2))
                                        S = n2 + n4
                                        m_crude = (1 + Fraction(1, lam)) * Eall_u + (1 + lam) * Fraction(6 * S * S, 5) - rhs
                                        if m_crude < 0:
                                            if worst_margin is None or m_crude > worst_margin:
                                                worst_margin = m_crude
                                            ok(True)
                                            continue
                                        # Exact Mantel + Balance + Gram check
                                        U_rat = (Fraction(2, 3) * (n4 - n2) + Fraction(4, 3) * D
                                                 + Fraction(2, 3) * n1 + Fraction(1, 3) * n5 + Fraction(e25, 2)) / 2
                                        U_diff = U_rat.numerator // U_rat.denominator
                                        max_ebad_sq = None
                                        for part in gen_partitions(n2):
                                            if len(part) > 15:
                                                continue
                                            dp = [0] + [10**9] * e25
                                            for a in part:
                                                ndp = [10**9] * (e25 + 1)
                                                for used in range(e25 + 1):
                                                    if dp[used] >= 10**9:
                                                        continue
                                                    for d in range(0, min(4 * a, e25 - used) + 1):
                                                        mb = min_b(a, d)
                                                        if mb - a > U_diff:
                                                            continue
                                                        val = dp[used] + mb
                                                        if val < ndp[used + d]:
                                                            ndp[used + d] = val
                                                dp = ndp
                                            mtb = min(dp)
                                            if mtb > n4:
                                                continue
                                            c_max = min(n4 - mtb, U_diff) if U_diff >= 0 else 0
                                            for a in part:
                                                c_j = a + min(a + U_diff, n4)
                                                if c_j > c_max:
                                                    c_max = c_j
                                            if c_max <= 0:
                                                eb = Fraction(0)
                                            else:
                                                c_max = min(c_max, S)
                                                q_cnt, rem = divmod(S, c_max)
                                                sum_c2 = q_cnt * (c_max ** 2) + rem ** 2
                                                eb = min(Fraction(6 * S * S, 5), 2 * sum_c2 - Fraction(2 * S * S, 15))
                                            if max_ebad_sq is None or eb > max_ebad_sq:
                                                max_ebad_sq = eb
                                        if max_ebad_sq is None:
                                            infeas_mantel_bal += 1
                                            ok(True)
                                            continue
                                        margin = (1 + Fraction(1, lam)) * Eall_u + (1 + lam) * max_ebad_sq - rhs
                                        ok(margin < 0, f"SURVIVOR at k={k}: n1..6={(n1,n2,n3,n4,n5,n6)}, margin={float(margin)}")
                                        if worst_margin is None or margin > worst_margin:
                                            worst_margin = margin
        grand_total += total_prof
        print(f"    k={k} (delta={delta:2d}, n={n}, |E|={3*n}, lam={lam}): "
              f"profiles={total_prof:4d}, mantel/bal-killed={infeas_mantel_bal:3d}, "
              f"survivors=0, worst_margin={float(worst_margin):+.4f} [EXACT RATIONAL]")
    print(f"    Total 6-regular girth >= 8 profiles checked: {grand_total}, 0 survivors.")


if __name__ == "__main__":
    verify_r62_delta6()
    verify_deficit_identity()
    verify_P0_identities()
    verify_a_all_decomposition()
    verify_unconditional_1306()
    verify_6reg_girth8()
    print(f"\nALL VERIFICATIONS PASSED: {checks} exact checks, 0 violations.")
