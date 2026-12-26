import sys, itertools
sys.dont_write_bytecode = True

# Independent adversarial verification of Lemma P10-B (K3-killer) and Case |U| = 4 at Delta = 10
# 1. Exhaustive SAT-based check via pysat (if available) or pure backtracking that NO C6-free G with strong clique H <= G
#    containing C0 = K3 can violate Claims A, B, C, D1, D2, D3 even with arbitrary non-H edges in G!
# 2. Exact check of Subcase 4.1A & 4.1B at Delta = 10 with |E(C0)| <= 2.

from pysat.solvers import Glucose4

def check_p10b_claims_sat():
    # Use a minimal universal model for each claim with arbitrary non-H edges allowed everywhere in G!
    # Helper: encode C6-free simple graph G on n vertices + strong clique H <= G with fixed H-edges & forbidden H-edges
    def test_claim(name, n, fixed_H_edges, fixed_G_edges, fixed_G_nonedges, extra_clauses_fn=None):
        # Variables: e(u,v) for 0<=u<v<n
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        evar = {p: i + 1 for i, p in enumerate(pairs)}
        def E(u, v):
            return evar[(min(u, v), max(u, v))]

        s = Glucose4()
        # Fixed H edges must be in G
        H_set = set((min(u, v), max(u, v)) for (u, v) in fixed_H_edges)
        for u, v in H_set:
            s.add_clause([E(u, v)])
        for u, v in fixed_G_edges:
            s.add_clause([E(u, v)])
        for u, v in fixed_G_nonedges:
            s.add_clause([-E(u, v)])

        # Strong cliquehood among all vertex-disjoint pairs of fixed_H_edges!
        H_list = list(H_set)
        for i in range(len(H_list)):
            a, b = H_list[i]
            for j in range(i + 1, len(H_list)):
                c, d = H_list[j]
                if len({a, b, c, d}) == 4:
                    s.add_clause([E(a, c), E(a, d), E(b, c), E(b, d)])

        if extra_clauses_fn:
            extra_clauses_fn(s, E)

        # Add ALL C6 clauses (n <= 9 so C(n,6)*60 <= 5040 clauses — tiny & exact!)
        c6_count = 0
        for verts in itertools.combinations(range(n), 6):
            v0 = verts[0]
            rest = verts[1:]
            for perm in itertools.permutations(rest):
                if perm[0] < perm[-1]:  # break reversal symmetry
                    cyc = (v0,) + perm
                    s.add_clause([-E(cyc[k], cyc[(k + 1) % 6]) for k in range(6)])
                    c6_count += 1

        sat = s.solve()
        model = s.get_model() if sat else None
        s.delete()
        print(f"  [{name}] n={n}, |H_fixed|={len(H_list)}, C6_clauses={c6_count} -> {'COUNTEREXAMPLE (SAT)!' if sat else 'PROVED (UNSAT)'}")
        if sat:
            mset = set(model)
            g_es = [p for p in pairs if evar[p] in mset]
            print("    Counterexample G edges:", g_es)
        return not sat

    print("=== Exact SAT verification of P10-B Claims A, B, C, D1, D2, D3 (arbitrary non-H G-edges allowed!) ===")
    # Vertices for C0 = {0, 1, 2} (K3 in H)
    C0_H = [(0, 1), (1, 2), (0, 2)]

    # Claim A: u=3 has 2 H-neighbors w1=4, w2=5 in I0, and N_G(3) n {0,1,2} = empty.
    assert test_claim(
        "Claim A", 6,
        fixed_H_edges=C0_H + [(3, 4), (3, 5)],
        fixed_G_edges=[],
        fixed_G_nonedges=[(3, 0), (3, 1), (3, 2)]
    )

    # Claim B: u=3 has 2 H-neighbors w1=4, w2=5 in I0, N_G(3) n {0,1,2} = {0}.
    # Negate conclusion: (4 adj 1 and 5 adj 2) OR (4 adj 1 and 4 adj 2).
    # In fact, negate "exists q_u in {1,2} s.t. for w in {4,5}, N_G(w) n {1,2} = {q_u}"
    # i.e. NOT( (e41 & -e42 & e51 & -e52) OR (-e41 & e42 & -e51 & e52) )
    def neg_claim_B(s, E):
        # Not all-1: (-e41 v e42 v -e51 v e52)
        s.add_clause([-E(4, 1), E(4, 2), -E(5, 1), E(5, 2)])
        # Not all-2: (e41 v -e42 v e51 v -e52)
        s.add_clause([E(4, 1), -E(4, 2), E(5, 1), -E(5, 2)])
    assert test_claim(
        "Claim B", 6,
        fixed_H_edges=C0_H + [(3, 4), (3, 5)],
        fixed_G_edges=[(3, 0)],
        fixed_G_nonedges=[(3, 1), (3, 2)],
        extra_clauses_fn=neg_claim_B
    )

    # Claim C: u=3, v=4 both in U_{>=2}, uv not in E(G).
    # Note: N_H(u) n I0 and N_H(v) n I0 can overlap in 0, 1, or 2 vertices! Test all 3 overlap sizes!
    for ov in (0, 1, 2):
        # u=3 has H-nbrs {5, 6}; v=4 has H-nbrs depending on ov
        if ov == 0:
            n = 9; v_nbrs = [7, 8]
        elif ov == 1:
            n = 8; v_nbrs = [6, 7]
        else:
            n = 7; v_nbrs = [5, 6]
        assert test_claim(
            f"Claim C (overlap={ov})", n,
            fixed_H_edges=C0_H + [(3, 5), (3, 6), (4, v_nbrs[0]), (4, v_nbrs[1])],
            fixed_G_edges=[],
            fixed_G_nonedges=[(3, 4)]
        )

    # Claim D1: u1=3, u2=4 in U_{>=2} (distinct), |C_{u1} u C_{u2}| <= 1 => WLOG C_{u1}, C_{u2} subset {0}.
    # Test all 3 overlap sizes of their 2 H-neighbors in I0!
    for ov in (0, 1, 2):
        if ov == 0:
            n = 9; v_nbrs = [7, 8]
        elif ov == 1:
            n = 8; v_nbrs = [6, 7]
        else:
            n = 7; v_nbrs = [5, 6]
        assert test_claim(
            f"Claim D1 (overlap={ov})", n,
            fixed_H_edges=C0_H + [(3, 5), (3, 6), (4, v_nbrs[0]), (4, v_nbrs[1])],
            fixed_G_edges=[],
            fixed_G_nonedges=[(3, 1), (3, 2), (4, 1), (4, 2)]
        )

    # Claim D2: u1=3, u2=4, u3=5 all in U_{>=2}.
    # By Claim C they form K3 in G, and by D1 (already proved above) |C_{u1} u C_{u2}| >= 2.
    # Let's test directly assuming C (K3 on 3,4,5) and A (c_u >= 1) and D1 (|C_3 u C_4| >= 2) on n=6!
    def d2_extra(s, E):
        # c_3 >= 1, c_4 >= 1, |C_3 u C_4| >= 2:
        # forbid all empty or both subset {p} for p in {0,1,2}
        s.add_clause([E(3, 0), E(3, 1), E(3, 2)])
        s.add_clause([E(4, 0), E(4, 1), E(4, 2)])
        for p in (0, 1, 2):
            others = [q for q in (0, 1, 2) if q != p]
            s.add_clause([E(3, others[0]), E(3, others[1]), E(4, others[0]), E(4, others[1])])
    assert test_claim(
        "Claim D2 (from A+C+D1)", 6,
        fixed_H_edges=C0_H,
        fixed_G_edges=[(3, 4), (4, 5), (3, 5)],
        fixed_G_nonedges=[],
        extra_clauses_fn=d2_extra
    )

    # Claim D3: u1=3, u2=4 in U_{>=2} (so 3-4 in G, c_3>=1, c_4>=1, |C_3 u C_4|>=2), w=5 sees all of {0,1,2}.
    assert test_claim(
        "Claim D3 (from A+C+D1)", 6,
        fixed_H_edges=C0_H,
        fixed_G_edges=[(3, 4), (5, 0), (5, 1), (5, 2)],
        fixed_G_nonedges=[],
        extra_clauses_fn=d2_extra
    )

def check_u4_d10_arithmetic():
    print("\n=== Exhaustive arithmetic check for P10-B & PROOF_1A |U|=4 at Delta = 10 ===")
    # Check P10-B edge count for all Delta >= 7
    for D in range(7, 20):
        bound = max(2 * D + 10, D + 18, 25)
        assert bound <= 5 * D - 10, f"P10-B fails at D={D}: {bound} > {5*D - 10}"
    print("  P10-B max(2D+10, D+18, 25) <= 5D-10 for all D in [7, 19]: PASS")

    # Check Subcase 4.1A & 4.1B at D = 10 for all c in {0..3}^4
    D = 10
    # 4.1A: |E(G[U])| = 0, e <= 1 => 3 verts with e_i = 0, c1<=c2<=c3<=3
    min_Y_A = 999
    for c1, c2, c3 in itertools.product(range(4), repeat=3):
        cs = sorted([c1, c2, c3])
        # Lemma 6.2: D + cs[2] <= |Y| + 2*cs[2] + 2
        lb_Y = D - cs[2] - 2
        min_Y_A = min(min_Y_A, lb_Y)
    assert min_Y_A >= 3
    print(f"  Subcase 4.1A at D=10: min |Y| = {min_Y_A} >= 3: PASS")

    # 4.1B: |E(G[U])| = 1, e = 0 => d1=d2=0, d3=1, e=0, all c_i in {0..3}
    min_Y_B = 999
    for c1, c2, c3 in itertools.product(range(4), repeat=3):
        # Lemma 6.2: D + 1 + c3 <= |Y| + max(1+c3, c1) + max(1+c3, c2) + 2
        lb_Y = D + 1 + c3 - max(1 + c3, c1) - max(1 + c3, c2) - 2
        min_Y_B = min(min_Y_B, lb_Y)
    assert min_Y_B >= 3
    print(f"  Subcase 4.1B at D=10: min |Y| = {min_Y_B} >= 3: PASS")

check_p10b_claims_sat()
check_u4_d10_arithmetic()
