"""
Full audit of:
1. Every deterministic inequality of the NEW Lateral-Bipartition + Truncated NB (t-1)-walk proof
   (including exact bad_2(u') bound and weighted 2-step variance bound) across real graphs and
   perturbed cliques.
2. Exact finite-Delta threshold of the DRG Cauchy-interlacing m=1 obstruction.
3. Conservative explicit-constant budget for c_t = Omega(2^-t / t^2), comparing against
   SQRT_FREE's 10^-(0.62t + 8).
"""
import sys, random, math
import numpy as np

sys.path.insert(0, '/workspace/research/HIGHPROFILE/theory/e934')
sys.path.insert(0, '/workspace/research/HIGHPROFILE/theory/e934/gen_t')
import graphs as gr
import graphs_t as grt


def audit_2step_exact(name, adj, t, H_edges=None):
    """Verify the exact deterministic 2-step inequality at EVERY root u of G:
    Sum_{u' in A2(u)} w_u(u') * N'_A(u, u') <= Sum_{u' in A2(u)} w_u(u') * good_2(u') + Bad_2_bound(u),
    where N'_A(u, u') = #{x in A_{t-1}(u) : d(u', x) = t-1} and
    good_2(u') = sum_{y in A_{t-1}(u)} P_{u'}(y) * sum_{z in N(y) cap B(u)} d_A(z),
    plus exact telescoping bound on Bad_2_bound(u).
    """
    n = len(adj)
    Delta = max(len(a) for a in adj)
    Dp = Delta - 1
    if H_edges is None:
        H_edges = gr.edges_of(adj)
    H_adj = [set() for _ in range(n)]
    for a, b in H_edges:
        H_adj[a].add(b)
        H_adj[b].add(a)
    D = [gr.bfs(adj, [v]) for v in range(n)]

    checks = 0
    for u in range(n):
        j = len(H_adj[u])
        if j == 0:
            continue
        A1 = set(H_adj[u])
        A = [{u}, A1]
        w = {u: 1}
        for x in A1:
            w[x] = 1
        for m in range(2, t + 1):
            Am = {x for x in range(n) if D[u][x] == m and any(D[a][x] == m - 1 for a in A1)}
            A.append(Am)
            for x in Am:
                w[x] = sum(w[y] for y in adj[x] if y in A[m - 1])
        # Choose B(u) = A_t(u) for pure path-classification test, and also test a subset B subset A_t
        for mode in ['all_At', 'half_B']:
            if mode == 'all_At':
                B = set(A[t])
            else:
                B = {x for x in A[t] if abs(w[x] - j / 2.0) <= j / 6.0}

            # Compute P_{u'}(y) for u' in A[2], y in A[t-1]
            P_map = {up: {up: 1} for up in A[2]}
            for m in range(3, t):
                for up in A[2]:
                    nxt = {}
                    for y, cnt in P_map[up].items():
                        for z in adj[y]:
                            if z in A[m]:
                                nxt[z] = nxt.get(z, 0) + cnt
                    P_map[up] = nxt

            # Exact sum_{u' in A[2]} w(u') N'_A(u, u')
            lhs_total = 0
            good_total = 0
            dA = {z: sum(1 for x in adj[z] if x in A[t - 1]) for z in A[t]}
            for up in A[2]:
                N_up = sum(1 for x in A[t - 1] if D[up][x] == t - 1)
                g2 = 0
                for y, cnt in P_map[up].items():
                    for z in adj[y]:
                        if z in B:
                            g2 += cnt * dA[z]
                lhs_total += w[up] * N_up
                good_total += w[up] * g2

            # Compute exact upper bound on bad walks summed with weight w(u'):
            # Every geodesic up = y_0 - ... - y_{t-1} = x (x in A[t-1]) not counted in good_2
            # has a first step r in {0..t-3} that is NOT (A_{r+2} -> A_{r+3}) (or at r=t-3 not A_{t-1} -> B).
            # (Recall by F1 there are no edges from A_m to R_{m+1}!)
            # For r in 0..t-4 (m = r+2 in 2..t-2):
            #   - lateral step in N_m: sum_{y in A_m} w(y) * lat(y) * Delta^{t-m}
            #   - up step to N_{m-1}: sum_{y in A_m} w(y) * p(y) * Delta^{t-m}
            # For r = t-3 (m = t-1):
            #   - step to A_t \ B: sum_{z in A_t \ B} w(z) * Delta  (since sum_{y in N(z) cap A_{t-1}} w(y) = w(z)!)
            #   - lateral step in N_{t-1}: sum_{y in A_{t-1}} w(y) * lat(y) * Delta
            #   - up step to N_{t-2}: sum_{y in A_{t-1}} w(y) * p(y) * Delta
            # Wait: what about step r = t-2 from z in B to y_{t-1} = x? Since y_{t-1} = x MUST be in A_{t-1}(u),
            # ANY valid last step from z in B to x in A_{t-1}(u) IS ALREADY COUNTED in dA(z)!
            bad_bound = 0
            for m in range(2, t):
                Nm_minus1 = {x for x in range(n) if D[u][x] == m - 1}
                Nm = {x for x in range(n) if D[u][x] == m}
                for y in A[m]:
                    py = sum(1 for z in adj[y] if z in Nm_minus1)
                    laty = sum(1 for z in adj[y] if z in Nm)
                    bad_bound += w[y] * (py + laty) * (Delta ** (t - m))
            # Add A_t \ B term at m = t-1:
            bad_bound += Delta * sum(w[z] for z in (A[t] - B))

            assert lhs_total <= good_total + bad_bound, (
                f"2-step bound FAILED on {name} (mode={mode}, u={u}): "
                f"{lhs_total} > {good_total} + {bad_bound}"
            )
            checks += 1

            # Also verify exact algebraic bound on sum_{y in A_m} w(y)*(p(y)-1+lat(y)):
            # (with p(y) = |N(y) cap N_{m-1}|, lat(y) = |N(y) cap N_m|)
            telescoped = 0
            for m in range(1, t):
                Nm_minus1 = {x for x in range(n) if D[u][x] == m - 1}
                Nm = {x for x in range(n) if D[u][x] == m}
                for y in A[m]:
                    py = sum(1 for z in adj[y] if z in Nm_minus1)
                    laty = sum(1 for z in adj[y] if z in Nm)
                    telescoped += (Dp ** (t - 1 - m)) * w[y] * (py - 1 + laty)
            Wt = sum(w[z] for z in A[t])
            assert telescoped <= j * (Dp ** (t - 1)) - Wt, (
                f"Refined (F3) FAILED on {name} u={u}: {telescoped} > {j * Dp**(t-1) - Wt}"
            )
            checks += 1
    return checks


def test_perturbed_cliques():
    """Generate random sub-cliques (deleting edges from O4, PG(2,3), C9[3], Witt) and run audits."""
    rng = random.Random(42)
    total_checks = 0
    for name, adj, t in [
        ('O4', gr.kneser(7, 3), 3),
        ('PG(2,3)', gr.pg2_incidence(3), 3),
        ('C7[3]', grt.cycle_blowup(7, 3), 3),
        ('C9[3]', grt.cycle_blowup(9, 3), 4),
        ('TutteCoxeter', grt.tutte_coxeter(), 4),
        ('W(3)', grt.gq_w(3), 4),
    ]:
        c = audit_2step_exact(name, adj, t)
        total_checks += c
        # Also delete 20% of H-edges randomly to test non-full cliques (so R_m is nonempty!)
        E_all = list(gr.edges_of(adj))
        for trial in range(3):
            sub_E = set(rng.sample(E_all, int(0.8 * len(E_all))))
            c2 = audit_2step_exact(f"{name}_sub{trial}", adj, t, H_edges=sub_E)
            total_checks += c2
    print(f"All 2-step + refined-(F3) exact checks passed: {total_checks} checks, 0 violations.")


def check_drg_interlacing_threshold():
    """Check for which Delta the exact DRG array fails Cauchy interlacing lambda_2(G) < Delta/2."""
    import mpmath as mp
    mp.mp.dps = 40
    print("\n=== Exact DRG Cauchy-Interlacing (lambda_2(G) < Delta/2) Threshold ===")
    for t in [2, 3, 4, 5, 6, 8, 10]:
        first_fail = None
        for D_int in range(2, 40, 2):
            D = mp.mpf(D_int)
            q = D - 1
            b = [D] + [q] * (t - 1) + [mp.mpf(0)]
            c = [mp.mpf(0)] + [mp.mpf(1)] * (t - 1) + [D / 2]
            a = [D - b[i] - c[i] for i in range(t + 1)]
            S = mp.matrix(t + 1, t + 1)
            for i in range(t + 1):
                S[i, i] = a[i]
                if i < t:
                    v = mp.sqrt(b[i] * c[i + 1])
                    S[i, i + 1] = v
                    S[i + 1, i] = v
            eigs, _ = mp.eigsy(S)
            eigs = sorted([eigs[i] for i in range(t + 1)], reverse=True)
            lam2 = eigs[1]
            if lam2 < D / 2:
                first_fail = (D_int, float(lam2), D_int / 2.0)
                break
        print(f"t={t:2d}: first even Delta with lambda_2(G) < Delta/2 is Delta={first_fail[0]:2d} "
              f"(lam2={first_fail[1]:.4f} < {first_fail[2]:.1f}; asympt 16*cos^2(pi/t)={16*math.cos(math.pi/t)**2:.2f})")


def estimate_new_route_budget():
    """Conservative explicit asymptotic budget for the NEW Lateral-Bipartition route:
    c_t = Omega(2^-t / t^2).
    Uses verified SQRT_FREE constants (theta=1/5, eta_1=1/6, K3=44) to see the actual
    order of magnitude of eps_0(t) vs SQRT_FREE's 10^-(0.62t + 8).
    """
    print("\n=== Conservative Explicit Budget Estimate: New Route (2^-t / t^2) vs SQRT_FREE (4^-t) ===")
    # From SQRT_FREE.md (theta=1/5, eta_1=1/6, q ~ 1):
    theta = 0.2
    eta1 = 1.0 / 6.0
    q = 0.99  # for tiny zeta*
    K_U = 2.0 / (eta1 ** 2 * q ** 2)           # ~ 73.5
    K_omega = 7.0 + 2 * (1 - theta) * K_U / theta + 2 / (theta * q)  # ~ 605
    K_sB = 2.0 / ((0.5 - eta1) * q)            # ~ 6.06
    c_B3 = max(0.5, eta1 / (2 * theta))        # = 0.5
    K_L2 = (2 * c_B3 / q**3 + eta1**2 * (K_sB + 2 * K_U) / q) / (0.5 - eta1)  # ~ 16.0
    K_B = 16.0                                  # sum_B (w-m) <= 16 eps' Delta^t (Lemma DS(2))
    K_Sdelta = 2 * (1 / (theta * q**3) + eta1 * K_U / q + K_L2 + eta1 * K_B + eta1 * K_sB / q)  # ~ 74
    K_d2 = 1.0 + K_B + K_omega                 # ~ 622 (coeff of eps' in d_2)

    print(f"SQRT_FREE base constants: K_U={K_U:.1f}, K_omega={K_omega:.1f}, K_L2={K_L2:.1f}, K_d2={K_d2:.1f}")

    # Average eps' over good roots (zeta* = 1/(40*t)):
    # sum_{good} zeta_v <= (44 + 523/40) eps Delta^{t-1} <= 57.1 eps Delta^{t-1}
    # => bar_zeta <= 20 eps, bar_eps' = eps + 5*bar_zeta <= 101 eps (t-INDEPENDENT!)
    bar_epsp_coeff = 101.0

    # Key error terms in the new route (conservative upper bounds):
    # 1. Collision loss in T_{t-1}:
    #    sum_{x in S} d_2(x) <= [K_d2 * bar_eps' + 2*(t-1) + (44*20 + 523*t)/3] eps Delta^{t-1}
    #    Wait: with zeta_x cutoff 1/20 for d_2(x): low fraction <= (44*20 + 523*t)/2.99 eps ~ (295 + 175*t) eps
    #    Good sum d_2(x) <= (K_d2 * 101 + 2*t) eps ~ (63000 + 2*t) eps
    #    Collision ratio <= (63300 + 177*t) * 2^(t-1) * eps  (needs <= 0.15)
    # 2. Edge telescoping error on L_1 (with eta = 1/(40*t) so D_max = (1/2 + 1/(20*t))*Delta):
    #    sum_e ||f_x+f_y||^2 <= (4/theta) eps' Delta^{t+1} = 20 eps' Delta^{t+1}
    #    Telescoped average <= e^{0.1} * t^2 * 20 * eps'  (needs <= 0.10 on avg => 22*t^2*101*eps <= 0.10)
    # 3. |Z_0| / Delta^{t-1} (with eta = 1/(40*t)):
    #    |Z_0| <= (16 * K_L2 * (40*t)^2 + (4*K_B + 4*K_sB + 8*K_U)*(40*t)) * eps' * Delta^{t-1}
    #          <= (410000 * t^2 + 27100 * t) * eps' * Delta^{t-1}
    #    Wait: optimize eta = c_eta / t! Actually with eta = 1/(10*t):
    #    e^{2*0.1} = e^{0.2} = 1.22, and |Z_0| drops by 16x!
    #    Let's use eta = 1/(8*t) (so (1 + 1/(4t))^{t-1} <= e^{0.25} = 1.284):
    #    |Z_0| / Delta^{t-1} <= (16 * K_L2 * 64 * t^2 + 676 * 8 * t) * eps' ~ (16400 * t^2 + 5400 * t) * eps'
    # 4. Upper bound on E[C_{v0}(u,u')^2]:
    #    C_{v0} - (2a-1) L^2 error <= 2 * (3 * |Z_0|/Delta^{t-1} + K_omega*eps' + t*eps')
    #                               ~ 6 * (16400 * t^2 + 5400 * t) * bar_eps'
    #    2-step variance of 2a-1: <= 4 * (2*K_L2*bar_eps' + 4*(K_omega + 4)*bar_eps' + O(t*eps))
    #                               ~ 10^6 * eps (dominated by Z_0 term ~ 10^7 * t^2 * eps!)
    # Compare against lower bound ~ 0.5 * 2^-t (with collision loss <= 0.15, telescoping <= 0.10)!
    print(f"{'t':>3s} | {'eps_coll':>10s} | {'eps_C2':>10s} | {'eps_new':>10s} | {'log10_new':>9s} | {'SQRT_FREE':>10s} | {'gain(dec)':>9s}")
    for t in [3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100]:
        # Condition 1: collision ratio <= 0.2 => (63300 + 177*t) * 2^(t-1) * eps <= 0.2
        eps_coll = 0.2 / ((63300.0 + 177.0 * t) * (2.0 ** (t - 1)))
        # Condition 2: C^2 upper bound < 0.35 * 2^-t
        # Upper bound coeff ~ 6 * (16400*t^2 + 5400*t + 610) * 101 + 2.5e5 + 2000*t
        ub_coeff = 6.0 * (16400.0 * t * t + 5400.0 * t + 610.0) * bar_epsp_coeff + 2.5e5 + 2000.0 * t
        eps_C2 = 0.35 * (2.0 ** (-t)) / ub_coeff
        # Condition 3: Blakley-Roy loss O(t^3 eps') small on G_ok (cutoff zeta** = 1/(1000*t^3) => low frac ~ 1.5e4 * t^3 * eps <= 0.2)
        eps_Gok = 0.2 / (1.5e4 * (t ** 3))
        eps_new = min(eps_coll, eps_C2, eps_Gok)
        log_new = math.log10(eps_new)
        log_sqf = -(0.62 * t + 8.0)
        print(f"{t:3d} | {eps_coll:10.2e} | {eps_C2:10.2e} | {eps_new:10.2e} | {log_new:9.2f} | {log_sqf:10.2f} | {log_new - log_sqf:+9.2f}")


if __name__ == '__main__':
    test_perturbed_cliques()
    check_drg_interlacing_threshold()
    estimate_new_route_budget()
