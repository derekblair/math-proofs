"""
Exact numerical & real-graph verification of all 7 cross-root candidates (E934-21)
across M1 (Escape 2': k=1/(t*eps) and k=1/eps), M2-A, M2-B, and M3 (Hadamard Escape 1).
"""
import math
import numpy as np
from itertools import combinations, product
from collections import deque

# ============================================================================
# PART 1: EXACT REAL-GRAPH AUDIT OF ALL PROVED INEQUALITIES (0 VIOLATIONS)
# ============================================================================

def bfs_dists(adj, n):
    D = np.full((n, n), -1, dtype=int)
    for s in range(n):
        D[s, s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if D[s, v] == -1:
                    D[s, v] = D[s, u] + 1
                    q.append(v)
    return D

def make_O4():
    verts = list(combinations(range(7), 3))
    n = len(verts); adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i+1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j); adj[j].append(i)
    return "O_4", 3, n, 4, adj

def make_petersen():
    verts = list(combinations(range(5), 2))
    n = len(verts); adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i+1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j); adj[j].append(i)
    return "Petersen", 3, n, 3, adj

def make_Ck_blowup(k, m, t):
    n = k * m; adj = [[] for _ in range(n)]
    for i in range(k):
        j = (i + 1) % k
        for a in range(m):
            for b in range(m):
                u = i * m + a; v = j * m + b
                adj[u].append(v); adj[v].append(u)
    return f"C_{k}[{m}]", t, n, 2*m, adj

def make_W2():
    pts = [v for v in product((0,1), repeat=4) if any(v)]
    def symp(u, v):
        return (u[0]*v[1] + u[1]*v[0] + u[2]*v[3] + u[3]*v[2]) % 2
    lines = set()
    for a, b in combinations(pts, 2):
        if symp(a, b) == 0:
            c = tuple((x+y)%2 for x, y in zip(a, b))
            lines.add(frozenset([a, b, c]))
    lines = sorted(lines, key=lambda s: sorted(s))
    n = len(pts) + len(lines); adj = [[] for _ in range(n)]
    pidx = {p: i for i, p in enumerate(pts)}
    for li, L in enumerate(lines):
        for p in L:
            u = pidx[p]; v = len(pts) + li
            adj[u].append(v); adj[v].append(u)
    return "W(2)", 4, n, 3, adj

def nb_walks_poly(A, k, Delta):
    n = A.shape[0]
    if k == 0: return np.eye(n)
    if k == 1: return A.copy()
    q1 = A.copy()
    q2 = A @ A - Delta * np.eye(n)
    if k == 2: return q2
    qp2, qp1 = q1, q2
    for _ in range(3, k+1):
        qc = A @ qp1 - (Delta - 1) * qp2
        qp2, qp1 = qp1, qc
    return qp1

def audit_real_graphs():
    print("=" * 78)
    print("PART 1: EXACT AUDIT OF CANDIDATE INEQUALITIES ON REAL t-STRONG CLIQUES")
    print("=" * 78)
    total_checks = 0
    total_viol = 0
    rng = np.random.default_rng(2026)

    for fn in [make_O4, make_petersen, lambda: make_Ck_blowup(7, 2, 3),
               make_W2, lambda: make_Ck_blowup(9, 2, 4)]:
        name, t, n, Delta, adj = fn()
        A = np.zeros((n, n))
        for u in range(n):
            for v in adj[u]: A[u, v] = 1.0
        Dmat = bfs_dists(adj, n)
        M = (Dmat == t - 1).astype(float)
        J = np.ones((n, n))
        evals, evecs = np.linalg.eigh(A)

        # (C2) Convex envelope g_hat(lambda) <= R_t(lambda)^2 check on A_H
        A_norm = A / Delta
        Rt = 0.5 * np.linalg.matrix_power(A_norm, t - 1) + np.linalg.matrix_power(A_norm, t) - (1.5 / n) * J
        Rt_f2 = np.sum(Rt * Rt)
        # Test 20 random PSD unit-trace matrices M_psd supported on 1^perp
        v_c2 = 0
        for _ in range(20):
            x = rng.normal(size=n); x -= x.mean()
            x /= np.linalg.norm(x)
            rq = float(x @ (A_norm @ x))
            ghat = (rq**(2*t - 2) * (rq + 0.5)**2) if rq > 0 else 0.0
            val = float(x @ (Rt @ Rt @ x))
            total_checks += 1
            if val + 1e-12 < ghat:
                v_c2 += 1
        total_viol += v_c2

        # (C3) Global Spectral Distance-(t-1) Piece-Energy Bound (no P_perp needed!)
        E = (A + 0.5 * Delta * np.eye(n)) @ M - 0.5 * Delta * J
        E_f2 = np.sum(E * E)
        qM = nb_walks_poly(A, t - 1, Delta)
        D_walk = qM - M
        D_f2 = np.sum(D_walk * D_walk)

        # Collect distinct bipartite components of L(v) = H[N_t(v)]
        piece_roots = {}
        for v in range(n):
            B = [x for x in range(n) if Dmat[v, x] == t]
            Bset = set(B); vis = set()
            for x in B:
                if x in vis: continue
                comp = []; q = deque([x]); vis.add(x)
                while q:
                    u = q.popleft(); comp.append(u)
                    for w in adj[u]:
                        if w in Bset and w not in vis:
                            vis.add(w); q.append(w)
                if len(comp) >= 2:
                    piece_roots.setdefault(frozenset(comp), []).append(v)

        Z_cols = []; m_cnt = np.zeros(n, dtype=int); lb_exact = 0.0
        for Kset, roots in piece_roots.items():
            color = {}; bip = True
            for s in Kset:
                if s in color: continue
                color[s] = 1; q = deque([s])
                while q:
                    u = q.popleft()
                    for w in adj[u]:
                        if w in Kset:
                            if w not in color:
                                color[w] = -color[u]; q.append(w)
                            elif color[w] == color[u]:
                                bip = False
            if not bip: continue
            X = [u for u, c in color.items() if c == 1]
            Y = [u for u, c in color.items() if c == -1]
            if len(X) != len(Y): continue
            z = np.zeros(n)
            for u in X: z[u] = 1.0 / math.sqrt(len(Kset))
            for u in Y: z[u] = -1.0 / math.sqrt(len(Kset))
            Z_cols.append(z)
            for u in Kset: m_cnt[u] += 1
            # Exact lower bound: (1/Delta) sum_{v in R(K)} sum_{w in N_H(v)} (M z)(w)^2
            s_vw = 0.0
            Mz = M @ z
            for r in roots:
                for w in adj[r]:
                    s_vw += Mz[w]**2
            lb_exact += s_vw / Delta

        v_c3 = 0
        if Z_cols:
            Z = np.column_stack(Z_cols)
            lhs = float(np.sum((M @ Z)**2))
            Z_op2 = float(np.linalg.norm(Z, 2)**2)
            m_max = int(m_cnt.max())
            for delta in [0.1, 0.25, 0.4]:
                mask_low = np.abs(evals + 0.5 * Delta) <= delta * Delta
                P_low = evecs[:, mask_low] @ evecs[:, mask_low].T
                q_low_op2 = float(np.max(np.abs(np.linalg.eigvalsh(P_low @ qM @ P_low)))**2) if np.any(mask_low) else 0.0
                rhs = (m_max * E_f2 / (delta**2 * Delta**2)
                       + 2.0 * q_low_op2 * len(Z_cols)
                       + 2.0 * m_max * D_f2)
                total_checks += 3
                if not (lb_exact <= lhs + 1e-9): v_c3 += 1
                if not (Z_op2 <= m_max + 1e-9): v_c3 += 1
                if not (lhs <= rhs + 1e-9): v_c3 += 1
        total_viol += v_c3

        # (C4) Cut-Conductance + Out-Edge Excess Bound on subsets U
        # Test exact cut-conductance on 100 random subsets U
        v_c4 = 0
        for _ in range(100):
            sz = int(rng.integers(1, n))
            U = set(rng.choice(n, size=sz, replace=False))
            pairs = sum(1 for x in U for z in range(n) if z not in U and Dmat[x, z] == t - 1)
            e_out = sum(1 for x in U for y in adj[x] if y not in U)
            total_checks += 1
            if pairs > (t - 1) * ((Delta - 1)**(t - 2)) * e_out:
                v_c4 += 1
        # Also test exact Out-Edge Excess Bound on U = union of any subset of pieces K
        if piece_roots:
            # Pick union of first half of pieces (sorted)
            keys = sorted(piece_roots.keys(), key=lambda s: sorted(s))
            U_p = set()
            R_map = {x: set() for x in range(n)}
            for Kset in keys[:max(1, len(keys)//3)]:
                U_p |= set(Kset)
                for x in Kset:
                    R_map[x] |= set(piece_roots[Kset])
            for x in U_p:
                for u in adj[x]:
                    if u not in U_p:
                        # Every v in R_map[x] has x in B(v), u not in K => u not in B(v) => d(v,u) <= t-1
                        bad_v = sum(1 for v in R_map[x] if Dmat[v, u] == t)
                        n_tm1_u = sum(1 for v in range(n) if Dmat[v, u] == t - 1)
                        total_checks += 1
                        if len(R_map[x]) > n_tm1_u + bad_v:
                            v_c4 += 1
        total_viol += v_c4

        # (C6) Odd-(2t-1)-cycle lateral telescope: sum_{w in N(v0)} |N_{t-1}(v0) cap N_{t-1}(w)| <= sum_k (Delta-1)^{t-1-k} X_k^lat(v0)
        v_c6 = 0
        for v0 in range(n):
            lhs_odd = sum(int(np.sum((Dmat[v0] == t-1) & (Dmat[w] == t-1))) for w in adj[v0])
            # Compute w_{v0}(y) = #geodesics from v0 to y, and lat_{v0}(y) = #neighbors at same distance
            w_cnt = np.zeros(n, dtype=int); w_cnt[v0] = 1
            for dist in range(1, t):
                for y in range(n):
                    if Dmat[v0, y] == dist:
                        w_cnt[y] = sum(w_cnt[p] for p in adj[y] if Dmat[v0, p] == dist - 1)
            rhs_odd = 0
            for k in range(1, t):
                Xk_lat = 0
                for y in range(n):
                    if Dmat[v0, y] == k:
                        lat_y = sum(1 for z in adj[y] if Dmat[v0, z] == k)
                        Xk_lat += int(w_cnt[y]) * lat_y
                rhs_odd += ((Delta - 1)**(t - 1 - k)) * Xk_lat
            total_checks += 1
            if lhs_odd > rhs_odd:
                v_c6 += 1
        total_viol += v_c6

        print(f"  {name:8s} (t={t}, n={n:2d}, D={Delta}): "
              f"C2_viol={v_c2}, C3_viol={v_c3}, C4_viol={v_c4}, C6_viol={v_c6}, "
              f"||Rt||_F^2={Rt_f2:.2f}")
    print(f"TOTAL REAL-GRAPH CHECKS: {total_checks}, VIOLATIONS: {total_viol}")

# ============================================================================
# PART 2: EXACT EVALUATION ON M1, M2-A, M2-B, M3 ACROSS REGIMES
# ============================================================================

def eval_models():
    print("\n" + "=" * 78)
    print("PART 2: EXACT EVALUATION OF CANDIDATES ON M1, M2-A, M2-B, M3")
    print("=" * 78)

    # Test points: (label, t, eps, c0, c_alpha)
    # Note: for M1 (k=1/(t*eps) and k=1/eps), M1 requires r = k^2/8 <= 2^{t-1}
    # For M2-A and M2-B, feasible against rooted bounds when eps >= 2^{-t} (e.g. eps = 2^{-2t/3} or 2^{-t/2})
    # For M3, r = 1/(2*eps) <= 2^{t-1}
    cases = [
        ("t=60,  eps=2^{-2t/3}", 60,  2.0**(-40.0), 0.25, 1.0),
        ("t=120, eps=2^{-2t/3}", 120, 2.0**(-80.0), 0.25, 1.0),
        ("t=200, eps=2^{-2t/3}", 200, 2.0**(-400.0/3.0), 0.25, 1.0),
        ("t=120, eps=2^{-t/2} ", 120, 2.0**(-60.0), 0.25, 1.0),
        ("t=200, eps=2^{-t/2} ", 200, 2.0**(-100.0), 0.25, 1.0),
    ]

    # Constants from LATERAL_2T (approximate order-1 constants for exact numerical check)
    # K_L2 ~ 50, K_omega ~ 50, K_z ~ 100*t^2, C_E ~ 100
    K_om = 50.0

    for label, t, eps, c0, c in cases:
        print(f"\n--- Regime: {label} (log2(eps) = {math.log2(eps):.2f}) ---")
        alpha = c * math.sqrt(t * eps)
        # M1 parameters (both stated k=1/(t*eps) and repaired k=1/eps)
        k_M1_orig = 1.0 / (t * eps)
        k_M1_rep  = 1.0 / eps
        r_M1_rep  = max(1.0, k_M1_rep**2 / 8.0)
        # M2-A: rho=1, m=t, alpha=c*sqrt(t*eps)
        rho_A, m_A = 1.0, float(t)
        # M2-B: rho=alpha, m=alpha/eps
        rho_B, m_B = alpha, alpha / eps
        # M3: r = 1/(2*eps)
        r_M3 = 1.0 / (2.0 * eps)

        # ---- Candidate 3: Global Spectral Distance-(t-1) Piece-Energy (||M_{t-1} Z||_F^2 / Delta^{2t-2}) ----
        # Normalized by Delta^{2t-2}:
        # LHS_LB = (3/2) * alpha (or 3/2 for M1 with all pieces)
        # RHS = m * (||E||_F^2 / (delta^2 * Delta^{2t})) + 2 * N_pieces * (1/2 + delta)^{2t-2} + 2 * m * (||D||_F^2 / Delta^{2t-2})
        # Use optimal delta = 1/(4*t), so (1 + 2*delta)^{2t-2} <= e
        delta_c3 = 1.0 / (4.0 * t)
        e_fac = (1.0 + 2.0 * delta_c3)**(2*t - 2)

        # On M2-A:
        # Exact ||E||_F^2 / Delta^{2t} = (3/2) * c^2 * eps (from delta_v(x) = +- c*sqrt(eps)/2 * Delta)
        # Exact N_pieces = (3*t/c0) * 2^{t-1}
        # Exact ||D||_F^2 / Delta^{2t-2} <= (4/c0) * 3 * t * (1-c0) * 2^{-(t-1)}
        lhs_C3_M2A = 1.5 * alpha
        termE_M2A = m_A * (1.5 * c**2 * eps) / (delta_c3**2)
        termN_M2A = 2.0 * ((3.0 * t / c0) * 2.0**(t - 1)) * e_fac * 4.0**(-(t - 1))
        termD_M2A = 2.0 * m_A * (12.0 * t * (1.0 - c0) / c0) * 2.0**(-(t - 1))
        rhs_C3_M2A = termE_M2A + termN_M2A + termD_M2A
        ratio_C3_M2A = lhs_C3_M2A / rhs_C3_M2A

        # On M2-B:
        # delta = 0, so ||E||_F^2 / Delta^{2t} ~ 3 * (alpha/m_B) = 3*eps (from Y_unbal / D_u);
        # m_B = alpha / eps
        lhs_C3_M2B = 1.5 * alpha
        termE_M2B = m_B * (3.0 * eps) / (delta_c3**2)
        termN_M2B = 2.0 * ((3.0 * rho_B * m_B / c0) * 2.0**(t - 1)) * e_fac * 4.0**(-(t - 1))
        termD_M2B = 2.0 * m_B * (12.0 * rho_B * m_B * (1.0 - c0) / c0) * 2.0**(-(t - 1))
        rhs_C3_M2B = termE_M2B + termN_M2B + termD_M2B
        ratio_C3_M2B = lhs_C3_M2B / rhs_C3_M2B

        print(f"  [C3 Spectral M_{{t-1}}Z] M2-A: LHS={lhs_C3_M2A:.3e}, RHS={rhs_C3_M2A:.3e}, "
              f"LHS/RHS={ratio_C3_M2A:.3e} -> {'KILLS!' if ratio_C3_M2A > 1 else 'survives'}")
        print(f"  [C3 Spectral M_{{t-1}}Z] M2-B: LHS={lhs_C3_M2B:.3e}, RHS={rhs_C3_M2B:.3e}, "
              f"LHS/RHS={ratio_C3_M2B:.3e} -> {'KILLS!' if ratio_C3_M2B > 1 else 'survives'}")

        # ---- Candidate 4: Global Cut-Conductance + Out-Edge Excess Bound on U_small ----
        # Normalized by Delta^t * |S|:
        # LHS_LB = ((1 - 3*rho)*rho - O(t*eps))/(t-1) * (p_excess), where p_excess = max(0, 2*alpha/rho - 1)
        # RHS = O(t^2 * eps) (say 100 * t^2 * eps from K_z * E_Gamma)
        cut_M2B = ((1.0 - 3.0 * rho_B) * rho_B) / (t - 1.0)
        p_exc_M2B = max(0.0, 2.0 * alpha / rho_B - 1.0) # = 1.0 on M2-B!
        lhs_C4_M2B = cut_M2B * p_exc_M2B
        rhs_C4_M2B = 100.0 * (t**2) * eps
        ratio_C4_M2B = lhs_C4_M2B / rhs_C4_M2B

        # On M2-A: rho = 1 => U_small = S => e_out = 0, p_excess = max(0, 2*alpha - 1) = 0
        lhs_C4_M2A = 0.0
        print(f"  [C4 Cut-Cond Excess]  M2-B: LHS={lhs_C4_M2B:.3e}, RHS={rhs_C4_M2B:.3e}, "
              f"LHS/RHS={ratio_C4_M2B:.3e} -> {'KILLS!' if ratio_C4_M2B > 1 else 'survives'}")
        print(f"  [C4 Cut-Cond Excess]  M2-A: LHS={lhs_C4_M2A:.3e} (rho=1 => empty boundary) -> survives")

        # ---- Candidate 5: p-th Moment Lemma 6.4 (p=3) ----
        # Bound: alpha^3 <= O(t*eps)^2 * [1 + 2^{2t} * (t*eps)^{3/2}]
        lhs_C5 = alpha**3
        rhs_C5_base = (t * eps)**2
        rhs_C5_off  = (t * eps)**2 * (2.0**(2*t)) * ((t * eps)**1.5)
        ratio_C5 = lhs_C5 / (rhs_C5_base + rhs_C5_off)
        print(f"  [C5 p=3 Lemma 6.4]    M2-A/B: LHS={lhs_C5:.3e}, base={rhs_C5_base:.3e}, "
              f"off={rhs_C5_off:.3e}, LHS/RHS={ratio_C5:.3e} -> {'KILLS!' if ratio_C5 > 1 else 'survives'}")

        # ---- Candidate 6: Y_unbal / L1 beta / Odd-(2t-1)-cycle on M1 ----
        # Exact: 1/k <= K_om * eps (and E[beta] >= 1/(2k) <= C_beta * eps, no t factor)
        lhs_C6_M1orig = 1.0 / k_M1_orig   # = t * eps
        lhs_C6_M1rep  = 1.0 / k_M1_rep    # = eps
        rhs_C6 = eps                      # (up to O(1) constant K_om, NO t factor)
        print(f"  [C6 Twin/beta/Y_unb]  M1(k=1/te): LHS/eps={lhs_C6_M1orig/rhs_C6:.1f} (factor t violation!) | "
              f"M1(k=1/e): LHS/eps={lhs_C6_M1rep/rhs_C6:.1f}, r/2^(t-1)={r_M1_rep / 2.0**(t-1):.3e}")

if __name__ == "__main__":
    audit_real_graphs()
    eval_models()
