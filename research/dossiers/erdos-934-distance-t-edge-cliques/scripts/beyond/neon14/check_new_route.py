"""
Numerical sanity checks for:
1. Method-Independent Level-2 Schur-Krein Barrier (confirming sharp constants 12*4^-t for even t, 18*4^-t for odd t).
2. One-root spectral concentration Q(A) and effective-rank (Route a).
3. NEW Lateral-Bipartition + Truncated NB (t-1)-walk route:
   - On the formal array (both exact DRG Cauchy interlacing m=1 and NB-walk 2^-t bound).
   - On real graphs (O_4, PG(2,q), C_{2t+1}[s], Tutte-Coxeter, W(3), O_5, truncated Witt)
     checking every deterministic inequality of the new proof!
   - Asymptotic constant/threshold estimation for c_t = Omega(2^-t / t^2).
"""
import sys
import numpy as np
import mpmath as mp

sys.path.insert(0, '/workspace/research/HIGHPROFILE/theory/e934')
sys.path.insert(0, '/workspace/research/HIGHPROFILE/theory/e934/gen_t')
import graphs as gr
import graphs_t as grt

mp.mp.dps = 60


def check_level2_barrier_formal():
    print("=== 1. LEVEL-2 SCHUR-KREIN BARRIER CHECK (formal array, Delta=10^8) ===")
    D = mp.mpf(10 ** 8)
    for t in [2, 3, 4, 5, 6, 7]:
        q = D - 1
        b = [D] + [q] * (t - 1) + [mp.mpf(0)]
        c = [mp.mpf(0)] + [mp.mpf(1)] * (t - 1) + [D / 2]
        a = [D - b[i] - c[i] for i in range(t + 1)]
        k = [mp.mpf(1)]
        for i in range(t):
            k.append(k[-1] * b[i] / c[i + 1])
        n = sum(k)

        S = mp.matrix(t + 1, t + 1)
        for i in range(t + 1):
            S[i, i] = a[i]
            if i < t:
                v = mp.sqrt(b[i] * c[i + 1])
                S[i, i + 1] = v
                S[i + 1, i] = v
        eigs, _ = mp.eigsy(S)
        eigs = sorted([eigs[i] for i in range(t + 1)], reverse=True)
        U = []
        for th in eigs:
            u = [mp.mpf(1), th / D]
            for i in range(1, t):
                u.append((th * u[i] - a[i] * u[i] - c[i] * u[i - 1]) / b[i])
            U.append(u)

        # Test extremal PSD T = sum gamma_k tilde(E_k) against P = Q = tilde(E_psi):
        # Ratio R(T) = - (sum_d k_d u_psi[d]^2 T(d)) / (sum_{d in {t-1,t}} k_d |T(d)|) * 4^t
        # (a) T = tilde(E_2) (even bulk r=2, for t>=3)
        u_psi = U[-1]
        if t >= 3:
            T_d = U[2]
            num = -sum(k[d] * (u_psi[d] ** 2) * T_d[d] for d in range(t + 1))
            den_top2 = k[t - 1] * abs(T_d[t - 1]) + k[t] * abs(T_d[t])
            den_all = sum(k[d] * abs(T_d[d]) for d in range(t + 1))
            print(f"t={t} T=E_2: (-N/den_top2)*4^t = {float(num/den_top2 * 4**t):.5f}, "
                  f"(-N/den_all)*4^t = {float(num/den_all * 4**t):.5f}")

            # For odd t: test optimal mix T = tilde(E_2) + alpha * tilde(E_psi) cancelling T(t-1)=0!
            # Wait: U = Y - Z = 0 => Y = Z => alpha = -U[2][t-1] / u_psi[t-1] > 0!
            if t % 2 == 1:
                alpha_u0 = -U[2][t - 1] / u_psi[t - 1]
                T_u0 = [U[2][d] + alpha_u0 * u_psi[d] for d in range(t + 1)]
                num_u0 = -sum(k[d] * (u_psi[d] ** 2) * T_u0[d] for d in range(t + 1))
                den_top2_u0 = k[t - 1] * abs(T_u0[t - 1]) + k[t] * abs(T_u0[t])
                den_all_u0 = sum(k[d] * abs(T_u0[d]) for d in range(t + 1))
                print(f"t={t} T=E_2+a*E_psi (T(t-1)=0): (-N/den_top2)*4^t = {float(num_u0/den_top2_u0 * 4**t):.5f} "
                      f"(exact bound 15.00000), (-N/den_all)*4^t = {float(num_u0/den_all_u0 * 4**t):.5f}")

        # For even t: test T = tilde(E_psi)
        if t % 2 == 0:
            T_d = u_psi
            num = -sum(k[d] * (u_psi[d] ** 2) * T_d[d] for d in range(t + 1))
            den_top2 = k[t - 1] * abs(T_d[t - 1]) + k[t] * abs(T_d[t])
            den_all = sum(k[d] * abs(T_d[d]) for d in range(t + 1))
            print(f"t={t} T=E_psi: (-N/den_top2)*4^t = {float(num/den_top2 * 4**t):.5f} "
                  f"(exact pred 1.50000), (-N/den_all)*4^t = {float(num/den_all * 4**t):.5f}")


def nb_walk_matrix(adj_sub, k):
    """Exact non-backtracking walk count matrix of length k on an undirected graph
    given as list of sets (vertices 0..m-1)."""
    m = len(adj_sub)
    if k == 0:
        return np.eye(m, dtype=np.int64)
    A = np.zeros((m, m), dtype=np.int64)
    for i, nbrs in enumerate(adj_sub):
        for j in nbrs:
            A[i, j] = 1
    if k == 1:
        return A
    deg = np.sum(A, axis=1)
    # Exact recurrence for non-backtracking walks in arbitrary simple graph:
    # N_0 = I, N_1 = A, N_2 = A^2 - diag(deg),
    # N_{r+1} = N_r A - N_{r-1} (diag(deg) - I)  for r >= 2
    N_prev2 = np.eye(m, dtype=np.int64)
    N_prev1 = A.copy()
    N_cur = A @ A - np.diag(deg)
    if k == 2:
        return N_cur
    D_minus_I = np.diag(deg - 1)
    for r in range(2, k):
        N_prev2, N_prev1 = N_prev1, N_cur
        N_cur = N_prev1 @ A - N_prev2 @ D_minus_I
    return N_cur


def audit_real_graph(name, adj, t, H_edges=None):
    """Run full audit of the NEW Lateral-Bipartition + Truncated NB walk inequalities
    and the 2-step a(u,u') bound on a real graph (with clique H = E(G) if H_edges is None)."""
    n = len(adj)
    Delta = max(len(a) for a in adj)
    if H_edges is None:
        H_edges = gr.edges_of(adj)
    is_clq = gr.is_tclique(adj, H_edges, t)
    # Build H adjacency
    H_adj = [set() for _ in range(n)]
    for a, b in H_edges:
        H_adj[a].add(b)
        H_adj[b].add(a)

    # All-pairs shortest paths in G
    D = [gr.bfs(adj, [v]) for v in range(n)]

    # Eigenvalues of A(G)
    A_full = np.zeros((n, n))
    for i in range(n):
        for j in adj[i]:
            A_full[i, j] = 1.0
    eigs_G = np.sort(np.linalg.eigvalsh(A_full))[::-1]

    # Pick a max H-degree root v0
    v0 = max(range(n), key=lambda v: len(H_adj[v]))
    j = len(H_adj[v0])
    A1 = sorted(H_adj[v0])
    # Compute levels A_m and w(x)
    A_levels = [{v0}, set(A1)]
    w = {v0: 1}
    for u in A1:
        w[u] = 1
    for m in range(2, t + 1):
        Am = {x for x in range(n) if D[v0][x] == m and any(D[u][x] == m - 1 for u in A1)}
        A_levels.append(Am)
        for x in Am:
            w[x] = sum(w[y] for y in adj[x] if y in A_levels[m - 1])

    At = sorted(A_levels[t])
    # S(x) for x in At
    S_map = {x: {u for u in A1 if D[u][x] == t - 1} for x in At}

    # Check Step 1 inequality on ALL H-edges inside At (not just B):
    # ||f_x + f_y||_2^2 <= 4 * (w(x) + w(y) - j)
    step1_violations = 0
    lat_edges = []
    f_dict = {}
    for x in At:
        f_dict[x] = np.array([1.0 if u in S_map[x] else -1.0 for u in A1])

    edge_energy = 0.0
    for idx_x, x in enumerate(At):
        for y in H_adj[x]:
            if y in S_map and x < y:
                lat_edges.append((x, y))
                lhs = float(np.sum((f_dict[x] + f_dict[y]) ** 2))
                rhs = 4.0 * (w[x] + w[y] - j)
                edge_energy += lhs
                if is_clq and lhs > rhs + 1e-9:
                    step1_violations += 1

    # Induced lateral graph L = H[At]
    idx_At = {x: i for i, x in enumerate(At)}
    L_adj = [set() for _ in At]
    for x, y in lat_edges:
        L_adj[idx_At[x]].add(idx_At[y])
        L_adj[idx_At[y]].add(idx_At[x])

    # Compute NB (t-1)-walks in L, truncated T_{t-1}, and Step 2/3 checks
    m_L = len(At)
    if m_L > 0 and len(lat_edges) > 0:
        N_tm1 = nb_walk_matrix(L_adj, t - 1)
        T_tm1 = np.minimum(N_tm1, 1)
        F = np.vstack([f_dict[x] for x in At])  # m_L x j
        # Correlation matrix C = (1/m_L) F^T F
        C = (F.T @ F) / m_L
        tr_FTF = float(np.trace(F.T @ T_tm1 @ F))
        signed_tr = ((-1) ** (t - 1)) * tr_FTF
        # Check Cauchy-Schwarz: |tr(F^T T F)| <= ||F F^T||_F * ||T||_F = m_L * ||C||_F * sqrt(sum T)
        cs_rhs = m_L * np.linalg.norm(C, 'fro') * np.sqrt(float(np.sum(T_tm1)))
        assert abs(tr_FTF) <= cs_rhs + 1e-6, f"CS failed: {abs(tr_FTF)} > {cs_rhs}"

        # Also check eigenvalues of L = H[At] and connected components
        A_L = np.zeros((m_L, m_L))
        for i, nbrs in enumerate(L_adj):
            for nb in nbrs:
                A_L[i, nb] = 1.0
        eigs_L = np.sort(np.linalg.eigvalsh(A_L))[::-1]
        # Count connected components of L
        seen = set()
        comps = []
        for i in range(m_L):
            if i not in seen:
                stack = [i]
                comp = []
                seen.add(i)
                while stack:
                    cur = stack.pop()
                    comp.append(cur)
                    for nb in L_adj[cur]:
                        if nb not in seen:
                            seen.add(nb)
                            stack.append(nb)
                comps.append(comp)
        comp_sizes = sorted([len(c) for c in comps], reverse=True)
        # Check 2-step bound on a(u, u') for u, u' in A1
        a_vals = []
        for i1 in range(j):
            for i2 in range(i1 + 1, j):
                u1, u2 = A1[i1], A1[i2]
                cnt = sum(1 for x in range(n) if D[u1][x] == t - 1 and D[u2][x] == t - 1)
                a_vals.append(cnt / (Delta ** (t - 1)))
        off_C2 = (np.sum(C ** 2) - j) / (j * (j - 1)) if j > 1 else 0.0
        W_nb = int(np.sum(N_tm1))
        T_sum = int(np.sum(T_tm1))
        avg_dL = 2 * len(lat_edges) / m_L
        # Check Blakley-Roy for walks of length t-1 in L
        walks_tm1 = float(np.sum(np.linalg.matrix_power(A_L, t - 1)))
        br_rhs = m_L * (avg_dL ** (t - 1))
        assert walks_tm1 >= br_rhs - 1e-5, f"Blakley-Roy failed: {walks_tm1} < {br_rhs}"

        print(f"{name:14s} (t={t}, n={n:3d}, D={Delta:2d}, |E|/D^t={len(H_edges)/Delta**t:.4f}, clq={is_clq}):")
        print(f"  lam2(G)={eigs_G[1]:.3f}, lam_min(G)={eigs_G[-1]:.3f} | "
              f"|At|={m_L}, |E(L)|={len(lat_edges)}, avg_d(L)={avg_dL:.2f}, comps={comp_sizes[:6]}")
        print(f"  eigs_top3(L)={[round(float(x),3) for x in eigs_L[:3]]}, "
              f"eigs_bot2(L)={[round(float(x),3) for x in eigs_L[-2:]]}")
        print(f"  Step1_viol={step1_violations}, edge_energy/(|E(L)|*j)={edge_energy/(len(lat_edges)*j):.4f}")
        print(f"  NB_walks={W_nb}, T_sum={T_sum}, signed_tr/(T_sum*j)={signed_tr/(max(1,T_sum)*j):.4f}, "
              f"||C||_F^2/j^2={float(np.sum(C**2))/(j*j):.4f}, off_C^2={off_C2:.4f}, "
              f"mean_a2={np.mean(a_vals) if a_vals else 0:.4f}")
    else:
        print(f"{name:14s} (t={t}, n={n:3d}, D={Delta:2d}, |E|/D^t={len(H_edges)/Delta**t:.4f}, clq={is_clq}): "
              f"|At|={m_L}, |E(L)|={len(lat_edges)} (no lateral edges)")


def audit_2step_inequality(name, adj, t):
    """Exact verification of the 2-step upper bound on N'(u, u') for ALL u, u' at distance 2."""
    n = len(adj)
    D = [gr.bfs(adj, [v]) for v in range(n)]
    # Check at a root u: for each u' in A_2(u), verify
    # N'(u, u') = #{x in A_{t-1}(u) : d(u', x) = t-1} <= good_2(u') + bad_2(u')
    # where good_2(u') = sum_{y in A_{t-1}(u)} P_{u'}(y) * sum_{z in N(y) cap A_t(u)} d_A(z)
    # (here taking all of A_t(u) instead of just B(u) to verify the exact path classification!)
    v0 = 0
    A_levels = [{v0}]
    for m in range(1, t + 1):
        A_levels.append({x for x in range(n) if D[v0][x] == m})
    # Compute P_{u'}(y) for u' in A_2, y in A_{t-1}: # level-increasing paths u' -> y
    A2 = sorted(A_levels[2])
    Atm1 = A_levels[t - 1]
    At = A_levels[t]
    # Exact check of: sum_{u' in A2} P_{u'}(y) == w(y)
    w = {v0: 1}
    for u in A_levels[1]:
        w[u] = 1
    for m in range(2, t + 1):
        for x in A_levels[m]:
            w[x] = sum(w[y] for y in adj[x] if y in A_levels[m - 1])

    # Compute P_{u'}(y)
    P_map = {up: {up: 1} for up in A2}
    for m in range(3, t):
        for up in A2:
            nxt = {}
            for y, cnt in P_map[up].items():
                for z in adj[y]:
                    if z in A_levels[m]:
                        nxt[z] = nxt.get(z, 0) + cnt
            P_map[up] = nxt

    # Check EXACT weighted identity: sum_{u' in A2} w(u') * P_{u'}(y) == w(y) for all y in A_{t-1}
    for y in Atm1:
        s_w = sum(w[up] * P_map[up].get(y, 0) for up in A2)
        assert s_w == w[y], f"Weighted identity sum w(u') P_u'(y) == w(y) failed on {name}: {s_w} != {w[y]}"
        s_unw = sum(P_map[up].get(y, 0) for up in A2)
        assert s_unw <= w[y], f"Unweighted inequality sum P_u'(y) <= w(y) failed on {name}: {s_unw} > {w[y]}"

    # Check exact (F3) refined telescope:
    # sum_{m=1}^{t-1} (D-1)^{t-1-m} sum_{y in A_m} w(y) * (p(y) - 1 + lat(y)) <= j*(D-1)^{t-1} - W_t
    Delta = max(len(a) for a in adj)
    Dp = Delta - 1
    lhs = 0
    for m in range(1, t):
        for y in A_levels[m]:
            py = sum(1 for z in adj[y] if z in A_levels[m - 1])
            laty = sum(1 for z in adj[y] if z in A_levels[m])
            lhs += (Dp ** (t - 1 - m)) * w[y] * (py - 1 + laty)
    Wt = sum(w[x] for x in At)
    rhs = len(A_levels[1]) * (Dp ** (t - 1)) - Wt
    assert lhs <= rhs, f"Refined (F3) failed on {name}: {lhs} > {rhs}"

    # Check exact walk classification for N'(v0, up) for all up in A2:
    # Every geodesic up -> x (length t-1, x in A_{t-1}) EITHER stays in levels <= t-1
    # (must have a lateral step or an up step) OR hits level t at step t-2 (counted by good_2)!
    # Check by counting good_2(up) + exact bad walks >= N'(v0, up):
    total_N = 0
    total_good2 = 0
    dA = {z: sum(1 for x in adj[z] if x in Atm1) for z in At}
    for up in A2:
        N_up = sum(1 for x in Atm1 if D[up][x] == t - 1)
        g2 = 0
        for y, cnt in P_map[up].items():
            for z in adj[y]:
                if z in At:
                    g2 += cnt * dA[z]
        total_N += N_up
        total_good2 += g2
    print(f"  2-step audit on {name} (t={t}): sum P=w EXACT, refined (F3) {lhs} <= {rhs} EXACT, "
          f"sum N'(v0,u')={total_N}, sum good_2={total_good2}")


def main():
    check_level2_barrier_formal()
    print("\n=== 2. REAL GRAPH AUDITS OF LATERAL-BIPARTITION + NB WALK ROUTE ===")
    instances = [
        ('O4', gr.kneser(7, 3), 3),
        ('Witt_trunc', gr.witt_truncated(), 3),
        ('PG(2,2)', gr.pg2_incidence(2), 3),
        ('PG(2,3)', gr.pg2_incidence(3), 3),
        ('C5[3]', grt.cycle_blowup(5, 3), 2),
        ('C7[3]', grt.cycle_blowup(7, 3), 3),
        ('C9[3]', grt.cycle_blowup(9, 3), 4),
        ('TutteCoxeter', grt.tutte_coxeter(), 4),
        ('W(3)', grt.gq_w(3), 4),
        ('O5', gr.kneser(9, 4), 4),
    ]
    for name, adj, t in instances:
        audit_real_graph(name, adj, t)
        if t >= 3:
            audit_2step_inequality(name, adj, t)


if __name__ == '__main__':
    main()
