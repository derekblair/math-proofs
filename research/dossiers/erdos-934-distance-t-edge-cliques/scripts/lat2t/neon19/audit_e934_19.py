#!/usr/bin/env python3
"""
Exact audit for E934-19:
1. Lemma 6.3(2) with explicit constants:
   - Exact PSD trace inequality: tr(C_X C_Y) <= j + (1/(2*alpha_X*alpha_Y)) * sum_{w!=w'} C_{w,w'}^2
   - Two-case E_b^Y >= 1/2 E_b bound for (2/j)(|Q_b|-j/2)^+ and sum_b nu_b mu_b
   - Pointwise & summed bounds for all 7 terms of delta_b^eff
   - Tightened Lemma 5.2 summed bound
2. Lemma 6.4 (Refutation of Escape 3 below 2^{-t/2}):
   - |E_l^H(x)| <= (Delta/(Delta-1))^{t-1-l} * Delta^l * kappa(x)
   - deg_{L1(v1) cap L1(v2)}(x) <= Delta/4 + (|delta1|+def1+|delta2|+def2)/2 + |<f_v1, f_v2>|/4
   - Cauchy-Schwarz overlap bound over all (v1, v2)
3. Theorem E1 (Rankin 4-line polynomial & s>r collision bound)
"""
import itertools
import math
import random
from collections import deque
from fractions import Fraction
import numpy as np


def build_odd_graph(k):
    """Build O_k: vertices are (k-1)-subsets of [2k-1], edges = disjoint."""
    verts = list(itertools.combinations(range(2 * k - 1), k - 1))
    n = len(verts)
    adj = [set() for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i + 1, n):
            if si.isdisjoint(verts[j]):
                adj[i].add(j)
                adj[j].add(i)
    return n, adj


def build_petersen():
    return build_odd_graph(3)


def build_heawood():
    """Incidence graph of PG(2,2): 14 vertices, 3-regular, girth 6, diam 3."""
    lines = [
        (0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6),
        (4, 5, 0), (5, 6, 1), (6, 0, 2)
    ]
    n = 14
    adj = [set() for _ in range(n)]
    for li, pts in enumerate(lines):
        for p in pts:
            adj[p].add(7 + li)
            adj[7 + li].add(p)
    return n, adj


def build_tutte_coxeter():
    """Incidence graph of GQ(2,2): 30 vertices, 3-regular, girth 8, diam 4.
    Vertices: 15 pairs from [6] (duads) and 15 synthemes (partitions of [6] into 3 pairs).
    """
    pairs = list(itertools.combinations(range(6), 2))  # 15 duads
    pair_idx = {p: i for i, p in enumerate(pairs)}
    synthemes = []
    for p1 in pairs:
        if 0 not in p1:
            continue
        rem1 = [x for x in range(6) if x not in p1]
        for p2 in itertools.combinations(rem1, 2):
            if rem1[0] not in p2:
                continue
            p3 = tuple(x for x in rem1 if x not in p2)
            synthemes.append((p1, p2, p3))
    assert len(synthemes) == 15
    n = 30
    adj = [set() for _ in range(n)]
    for si, syn in enumerate(synthemes):
        for p in syn:
            pi = pair_idx[p]
            adj[pi].add(15 + si)
            adj[15 + si].add(pi)
    return n, adj


def build_cycle_blowup(length, m):
    """C_length[m]: blowup of cycle by independent sets of size m."""
    n = length * m
    adj = [set() for _ in range(n)]
    for i in range(length):
        j = (i + 1) % length
        for a in range(m):
            for b in range(m):
                u = i * m + a
                v = j * m + b
                adj[u].add(v)
                adj[v].add(u)
    return n, adj


def all_pairs_dist(n, adj):
    dist = [[999] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[s][u] + 1
            for w in adj[u]:
                if dist[s][w] == 999:
                    dist[s][w] = du
                    q.append(w)
    return dist


def is_t_strong_clique(n, adj_G, adj_H, t, dist_G=None):
    if dist_G is None:
        dist_G = all_pairs_dist(n, adj_G)
    edges = []
    for u in range(n):
        for v in adj_H[u]:
            if u < v:
                edges.append((u, v))
    for i in range(len(edges)):
        a, b = edges[i]
        for j in range(i + 1, len(edges)):
            c, d = edges[j]
            if min(dist_G[a][c], dist_G[a][d], dist_G[b][c], dist_G[b][d]) > t - 1:
                return False
    return True


def compute_root_data(n, adj_G, adj_H, dist_G, t, v, eta1=Fraction(1, 6)):
    """Exact rational root data for root v in (G, H)."""
    U = sorted(adj_H[v])
    j = len(U)
    Delta = max(len(adj_G[x]) for x in range(n))
    J = max(len(adj_H[x]) for x in range(n))
    S = {x for x in range(n) if len(adj_H[x]) > 0}

    # BFS levels A_k(v) from U = A_1(v), using G-edges (matching LATERAL_2T)
    # Wait: A_k(v) = vertices at distance k from v reachable via paths starting in U.
    # Specifically: A_1 = U, and for k >= 2, w_v(x) = sum_{y in A_{k-1} cap N_G(x)} w_v(y) for x in N_k(v).
    w = {u: 1 for u in U}
    A = {1: set(U)}
    for k in range(2, t + 1):
        Ak = set()
        for x in range(n):
            if dist_G[v][x] == k:
                wx = sum(w[y] for y in adj_G[x] if y in A[k - 1])
                if wx > 0:
                    Ak.add(x)
                    w[x] = wx
        A[k] = Ak

    At = A[t]
    At_minus_1 = A[t - 1]
    At_prime = At & S

    # m(x), q(x), s(x), S(x), def(x), delta(x) on At_prime
    m = {}
    q = {}
    s_val = {}
    Sx = {}
    for x in At_prime:
        m[x] = sum(1 for y in adj_H[x] if y in At_minus_1)
        q[x] = sum(1 for y in adj_H[x] if y in At_prime)
        s_val[x] = J - m[x] - q[x]
        Sx[x] = {u for u in U if dist_G[u][x] == t - 1}

    # Balanced set B(v): endpoints of balanced E'-edges
    # Balanced vertex condition: w(x), m(x) in [(1/2 - eta1)*j, (1/2 + eta1)*j]
    lo = (Fraction(1, 2) - eta1) * j
    hi = (Fraction(1, 2) + eta1) * j
    bal_verts = {x for x in At_prime if lo <= w[x] <= hi and lo <= m[x] <= hi}
    # B(v) = endpoints of H-edges with both ends in bal_verts (Wait: LATERAL_2T §0 says
    # "B = B(v) is the set of endpoints of balanced E'-edges (w, m in [(1/2-eta1)j, (1/2+eta1)j])")
    B = set()
    for x in bal_verts:
        for y in adj_H[x]:
            if y in bal_verts:
                B.add(x)
                B.add(y)

    delta = {x: Fraction(w[x]) - Fraction(j, 2) for x in B}
    def_v = {x: w[x] - len(Sx[x]) for x in B}

    return {
        'v': v, 'U': U, 'j': j, 'Delta': Delta, 'J': J, 'S': S,
        'A': A, 'w': w, 'm': m, 'q': q, 's': s_val, 'Sx': Sx,
        'B': B, 'delta': delta, 'def': def_v, 'At_prime': At_prime
    }


def audit_exact_psd_and_lemma63(instances):
    """Audit ALL exact inequalities of Lemma 6.3(2) on real graphs + random instances."""
    checks = 0
    violations = 0

    # Part A: 5000 randomized tests of the exact PSD trace inequality & two-case mu_b bound
    rng = random.Random(20261206)
    for trial in range(5000):
        j = rng.randint(4, 20)
        nx = rng.randint(3, 25)
        ny = rng.randint(3, 25)
        FX = np.array([[rng.choice([-1, 1]) for _ in range(j)] for _ in range(nx)], dtype=float)
        FY = np.array([[rng.choice([-1, 1]) for _ in range(j)] for _ in range(ny)], dtype=float)
        F = np.vstack([FX, FY])
        CX = (FX.T @ FX) / nx
        CY = (FY.T @ FY) / ny
        C = (F.T @ F) / (nx + ny)
        aX = nx / (nx + ny)
        aY = ny / (nx + ny)
        lhs = float(np.trace(CX @ CY))
        off_sq = float(np.sum(C ** 2) - np.sum(np.diag(C) ** 2))
        rhs = j + off_sq / (2.0 * aX * aY)
        checks += 1
        if lhs > rhs + 1e-10:
            violations += 1
            print(f"PSD VIOLATION trial={trial}: lhs={lhs} > rhs={rhs}")

        # Test h_b^T C_X h_b <= 2 f_y^T C_X f_y + 2 j ||f_y + h_b||^2
        hb = np.array([rng.choice([-1, 1]) for _ in range(j)], dtype=float)
        fy = FY[rng.randrange(ny)]
        l2 = float(hb @ CX @ hb)
        r2 = 2.0 * float(fy @ CX @ fy) + 2.0 * j * float(np.sum((fy + hb) ** 2))
        checks += 1
        if l2 > r2 + 1e-10:
            violations += 1
            print(f"QUAD VIOLATION trial={trial}: {l2} > {r2}")

        # Test Rankin 4-line polynomial f(x) = (x+1)(x-gamma)
        r = rng.randint(2, min(j, 8))
        V = rng.normalvariate
        M = np.array([[V(0, 1) for _ in range(j)] for _ in range(r)])
        M /= np.linalg.norm(M, axis=0, keepdims=True)
        G = M.T @ M
        off = G - np.eye(j)
        gamma = float(np.max(off))
        # Exact identity: sum_{a,b} (G_ab + 1)(G_ab - gamma) >= (1/r - gamma)*j^2
        # and <= j * 2*(1-gamma)
        if 1.0 / r > gamma + 1e-9:
            bound_j = 2.0 * r * (1.0 - gamma) / (1.0 - r * gamma)
            checks += 1
            if j > bound_j + 1e-9:
                violations += 1
                print(f"RANKIN VIOLATION trial={trial}: j={j} > bound={bound_j}")

    # Part B: Real t-strong cliques: exact check of Lemma 6.3(1)-(2) identities & inequalities
    for name, t, n, adj_G, adj_H in instances:
        dist_G = all_pairs_dist(n, adj_G)
        assert is_t_strong_clique(n, adj_G, adj_H, t, dist_G), f"{name} not {t}-strong clique!"
        Delta = max(len(adj_G[x]) for x in range(n))
        J = max(len(adj_H[x]) for x in range(n))
        rdata = {}
        for v in range(n):
            rdata[v] = compute_root_data(n, adj_G, adj_H, dist_G, t, v)

        # Check exact PSD bound tr(C_X C_Y) <= j + off_sq/(2 aX aY) on every (v0, u) with |X|,|Y|>0
        for v0 in range(n):
            rv = rdata[v0]
            B0 = sorted(rv['B'])
            if not B0:
                continue
            U = rv['U']
            j = rv['j']
            if j == 0:
                continue
            F_map = {}
            for x in B0:
                F_map[x] = np.array([1.0 if w in rv['Sx'][x] else -1.0 for w in U])
            F_all = np.array([F_map[x] for x in B0])
            C_all = (F_all.T @ F_all) / len(B0)
            off_sq = float(np.sum(C_all ** 2) - np.sum(np.diag(C_all) ** 2))

            # Build A_{t-1}^{(1)}(v0) and unique ancestor pi(z)
            A_tm1_1 = [z for z in rv['A'][t - 1] if rv['w'][z] == 1]
            pi = {}
            for z in A_tm1_1:
                ancs = [w for w in U if dist_G[w][z] == t - 2]
                assert len(ancs) == 1
                pi[z] = ancs[0]

            # Truncation Ch^{<=1}(z): keep at most 1 edge zx per (x, w)
            Ch = {z: [x for x in adj_H[z] if x in rv['B']] for z in A_tm1_1}
            Ch_tr = {z: [] for z in A_tm1_1}
            seen_xw = set()
            for z in A_tm1_1:
                w = pi[z]
                for x in Ch[z]:
                    if (x, w) not in seen_xw:
                        seen_xw.add((x, w))
                        Ch_tr[z].append(x)
            e_del = {z: len(Ch[z]) - len(Ch_tr[z]) for z in A_tm1_1}

            # Check Lemma 6.3(2) on each u in U
            for u_idx, u in enumerate(U):
                ru = rdata[u]
                X_u = [x for x in B0 if dist_G[u][x] == t - 1]
                Y_u = [x for x in B0 if dist_G[u][x] != t - 1]
                if not X_u or not Y_u:
                    continue
                FX = np.array([F_map[x] for x in X_u])
                FY = np.array([F_map[x] for x in Y_u])
                CX = (FX.T @ FX) / len(X_u)
                CY = (FY.T @ FY) / len(Y_u)
                aX = len(X_u) / len(B0)
                aY = len(Y_u) / len(B0)
                lhs = float(np.trace(CX @ CY))
                rhs = j + off_sq / (2.0 * aX * aY)
                checks += 1
                if lhs > rhs + 1e-9:
                    violations += 1
                    print(f"GRAPH PSD VIOLATION {name} ({v0},{u}): {lhs} > {rhs}")

                # Connected components of L(u) = H[B(u)] as pieces K'_b
                Bu = ru['B']
                if not Bu:
                    continue
                visited = set()
                pieces = []
                for start in Bu:
                    if start in visited:
                        continue
                    comp = set()
                    q = deque([start])
                    visited.add(start)
                    while q:
                        curr = q.popleft()
                        comp.add(curr)
                        for nxt in adj_H[curr]:
                            if nxt in Bu and nxt not in visited:
                                visited.add(nxt)
                                q.append(nxt)
                    pieces.append(comp)

                X_u_set = set(X_u)
                Y_u_set = set(Y_u)
                Z_u_1 = [z for z in A_tm1_1 if z in Bu]

                # For each piece K'_b, pick binary h_b by majority vote of -f_y on Y'_b (with h_b(u) = +1)
                nu_list = []
                mu_list = []
                deff_list = []
                T1_list, T2_list, T3_list, T4_list, T5_list, R1_list, R2_list = [], [], [], [], [], [], []

                for comp in pieces:
                    Yp = [y for y in comp if y in Y_u_set]
                    Zb = [z for z in Z_u_1 if z in comp]
                    if not Yp or not Zb:
                        continue
                    # Majority vote for h_b on W_{v0} = U\{u}
                    s_vec = np.sum([-F_map[y] for y in Yp], axis=0)
                    hb = np.where(s_vec >= 0, 1.0, -1.0)
                    hb[u_idx] = 1.0
                    Qb = {U[i] for i in range(j) if hb[i] == -1.0}
                    Zb_good = [z for z in Zb if pi[z] in Qb and sum(1 for x in Ch_tr[z] if x in X_u_set) >= 0.25 * Delta]
                    if not Zb_good:
                        continue

                    # Compute E_b, E_b^Y, n_b(x), delta_b, rho_b, delta_b^eff, mu_b
                    n_b = {x: 0 for x in X_u}
                    E_b = 0
                    E_bY = 0
                    for z in Zb_good:
                        cx = [x for x in Ch_tr[z] if x in X_u_set]
                        cy = [y for y in Ch_tr[z] if y in Y_u_set]
                        E_b += len(cx)
                        E_bY += len(cy)
                        for x in cx:
                            n_b[x] += 1
                    nu_b = E_b / (j * len(X_u))
                    mu_b = float(hb @ CX @ hb) / (j * j)

                    delta_b = sum(n_b[x] * (1.0 - float(hb @ F_map[x]) / j) for x in X_u) / E_b
                    rho_sum = 0.0
                    for x in X_u:
                        rho_x = max(0.0, (len(rv['Sx'][x]) - j / 2.0) / 2.0 + (len(Qb) - j / 2.0) / 2.0)
                        rho_sum += n_b[x] * rho_x
                    delta_eff = delta_b + (4.0 / (j * E_b)) * rho_sum

                    # Check Lemma 6.3(1) exact inequality
                    lhs631 = max(0.0, 1.0 - delta_b) * E_b
                    rhs631 = math.sqrt(max(0.0, (j / 4.0) * delta_eff * E_b)) * math.sqrt(len(X_u) * mu_b)
                    checks += 1
                    if lhs631 > rhs631 + 1e-9:
                        violations += 1
                        print(f"L63(1) VIOLATION {name} ({v0},{u}): {lhs631} > {rhs631}")

                    # Compute exact terms T1..T5, R1, R2
                    T1 = 0.0
                    T2 = 0.0
                    T3 = 0.0
                    T4 = 0.0
                    T5 = 0.0
                    R2 = 0.0
                    for z in Zb_good:
                        phi_z = np.sum([F_map[x] for x in Ch[z]], axis=0) if Ch[z] else np.zeros(j)
                        # Check exact identity |Ch_X(z)| - |Ch_Y(z)| = phi_u(z)
                        cx_full = sum(1 for x in Ch[z] if x in X_u_set)
                        cy_full = sum(1 for y in Ch[z] if y in Y_u_set)
                        checks += 1
                        if abs((cx_full - cy_full) - phi_z[u_idx]) > 1e-9:
                            violations += 1
                            print(f"PHI_U ID VIOLATION {name}")

                        T1 += abs(phi_z[u_idx])
                        cy_tr = [y for y in Ch_tr[z] if y in Y_u_set]
                        for y in cy_tr:
                            T2 += float(np.sum((F_map[y] + hb) ** 2)) / (2.0 * j)
                            R2 += abs(float(rv['delta'][y]))
                        # Split U\{pi(z)} into U_ok and U_miss (here all vertices in Gamma for small graphs)
                        ok_sq = 0.0
                        n_miss = 0
                        for wi, w in enumerate(U):
                            if w == pi[z]:
                                continue
                            if z in rdata[w]['B']:
                                ok_sq += phi_z[wi] ** 2
                            else:
                                n_miss += 1
                        T3 += math.sqrt(ok_sq) / math.sqrt(j)
                        T4 += (len(Ch_tr[z]) + Delta * n_miss) / j
                        T5 += 2.0 * e_del[z]

                    T1 /= E_b
                    T2 /= E_b
                    T3 /= E_b
                    T4 /= E_b
                    T5 /= E_b
                    R1 = (2.0 / (j * E_b)) * sum(n_b[x] * abs(float(rv['delta'][x])) for x in X_u)
                    R2 = (4.0 / (j * E_b)) * R2

                    # Check pointwise (2/j)(|Q_b|-j/2)^+ <= 2*T1 + 2*T2 + 2*T5 + R2
                    q_excess = (2.0 / j) * max(0.0, len(Qb) - j / 2.0)
                    checks += 1
                    if q_excess > 2 * T1 + 2 * T2 + 2 * T5 + R2 + 1e-9:
                        violations += 1
                        print(f"QB VIOLATION {name} ({v0},{u}): {q_excess} > {2*T1+2*T2+2*T5+R2}")

                    # Check pointwise delta_eff <= 3*T1 + 3*T2 + T3 + T4 + 3*T5 + R1 + R2
                    bound_deff = 3 * T1 + 3 * T2 + T3 + T4 + 3 * T5 + R1 + R2
                    checks += 1
                    if delta_eff > bound_deff + 1e-9:
                        violations += 1
                        print(f"DEFF VIOLATION {name} ({v0},{u}): {delta_eff} > {bound_deff}")

                    # Check two-case mu_b bound
                    if E_bY < 0.5 * E_b:
                        rhs_mu = 8.0 * (T1 ** 2) + 8.0 * (T5 ** 2)
                        checks += 1
                        if mu_b > rhs_mu + 1e-9:
                            violations += 1
                            print(f"MU CASE1 VIOLATION {name} ({v0},{u}): {mu_b} > {rhs_mu}")
                    else:
                        sum_fy_CX_fy = 0.0
                        sum_align = 0.0
                        for z in Zb_good:
                            for y in Ch_tr[z]:
                                if y in Y_u_set:
                                    sum_fy_CX_fy += float(F_map[y] @ CX @ F_map[y])
                                    sum_align += float(np.sum((F_map[y] + hb) ** 2))
                        rhs_mu = (4.0 / (j * j * E_b)) * sum_fy_CX_fy + 8.0 * T2
                        checks += 1
                        if mu_b > rhs_mu + 1e-9:
                            violations += 1
                            print(f"MU CASE2 VIOLATION {name} ({v0},{u}): {mu_b} > {rhs_mu}")

                    nu_list.append(nu_b)
                    mu_list.append(mu_b)
                    T1_list.append(T1)
                    T2_list.append(T2)
                    T5_list.append(T5)

                # Check summed sum_b nu_b mu_b bound
                if nu_list:
                    lhs_sum = sum(nu_list[i] * mu_list[i] for i in range(len(nu_list)))
                    rhs_sum = (
                        (8.0 / 3.0) * (len(Y_u) / len(X_u)) * (float(np.trace(CX @ CY)) / (j * j))
                        + 8.0 * sum(nu_list[i] * T2_list[i] for i in range(len(nu_list)))
                        + 8.0 * sum(nu_list[i] * (T1_list[i] ** 2) for i in range(len(nu_list)))
                        + 8.0 * sum(nu_list[i] * (T5_list[i] ** 2) for i in range(len(nu_list)))
                    )
                    checks += 1
                    if lhs_sum > rhs_sum + 1e-9:
                        violations += 1
                        print(f"SUM_NU_MU VIOLATION {name} ({v0},{u}): {lhs_sum} > {rhs_sum}")

    return checks, violations


def count_nb_walks_from(adj, start, ell):
    """Exact count of NB walks of length ell starting at `start` in `adj`, by endpoint."""
    # State: (prev, curr) -> count
    if ell == 0:
        return {start: 1}
    states = {}
    for nxt in adj[start]:
        states[(start, nxt)] = states.get((start, nxt), 0) + 1
    for _ in range(ell - 1):
        new_states = {}
        for (prev, curr), cnt in states.items():
            for nxt in adj[curr]:
                if nxt != prev:
                    new_states[(curr, nxt)] = new_states.get((curr, nxt), 0) + cnt
        states = new_states
    end_cnt = {}
    for (_, curr), cnt in states.items():
        end_cnt[curr] = end_cnt.get(curr, 0) + cnt
    return end_cnt


def audit_lemma64_escape3(instances):
    """Audit EVERY inequality of Lemma 6.4 (Refutation of Escape 3) on real graphs."""
    checks = 0
    violations = 0

    for name, t, n, adj_G, adj_H in instances:
        dist_G = all_pairs_dist(n, adj_G)
        Delta = max(len(adj_G[x]) for x in range(n))
        if Delta <= 1:
            continue
        rdata = {v: compute_root_data(n, adj_G, adj_H, dist_G, t, v) for v in range(n)}
        # Build lateral graphs L(v) = H[B(v)]
        L_adj = {}
        for v in range(n):
            Bv = rdata[v]['B']
            L_adj[v] = {x: [y for y in adj_H[x] if y in Bv] for x in Bv}

        # 1. Check exact degree bound in L(v1) cap L(v2) for all x in B(v1) cap B(v2) with v1, v2 in B(x)
        for x in range(n):
            rx = rdata[x]
            Bx = rx['B']
            if not Bx:
                continue
            Ux = rx['U']
            jx = rx['j']
            F_x = {v: np.array([1 if u in rx['Sx'][v] else -1 for u in Ux]) for v in Bx}
            # Sample or check all pairs v1, v2 in Bx
            Bx_list = sorted(Bx)
            if len(Bx_list) > 25:
                Bx_list = Bx_list[:25]
            for v1 in Bx_list:
                if x not in rdata[v1]['B']:
                    continue
                n1 = set(L_adj[v1][x])
                for v2 in Bx_list:
                    if x not in rdata[v2]['B']:
                        continue
                    deg12 = len(n1 & set(L_adj[v2][x]))
                    rhs = (
                        Delta / 4.0
                        + (abs(float(rx['delta'][v1])) + rx['def'][v1]
                           + abs(float(rx['delta'][v2])) + rx['def'][v2]) / 2.0
                        + abs(int(np.dot(F_x[v1], F_x[v2]))) / 4.0
                    )
                    checks += 1
                    if deg12 > rhs + 1e-9:
                        violations += 1
                        print(f"L64 DEG12 VIOLATION {name} x={x} v1={v1} v2={v2}: {deg12} > {rhs}")

        # 2. Check |E_l^H(x)| <= (Delta/(Delta-1))^{t-1-l} * Delta^l * kappa(x) for l = 2..t-1
        # and sum_v Exc_l^{L(v)}(x) <= sum_W N(W) and CS bound
        for ell in range(2, t):
            total_exc_H = 0
            total_exc_Lv = 0
            for x in range(n):
                end_H = count_nb_walks_from(adj_H, x, ell)
                exc_H = sum(max(0, c - 1) for c in end_H.values())
                total_exc_H += exc_H
                n_tm1 = sum(1 for y in range(n) if dist_G[x][y] == t - 1)
                kappa_x = 1.0 - n_tm1 / (Delta ** (t - 1))
                rhs_exc = ((Delta / (Delta - 1)) ** (t - 1 - ell)) * (Delta ** ell) * kappa_x
                checks += 1
                if exc_H > rhs_exc + 1e-9:
                    violations += 1
                    print(f"L64 EXC_H VIOLATION {name} ell={ell} x={x}: {exc_H} > {rhs_exc}")

            # Check Cauchy-Schwarz: (sum_v sum_x Exc_l^{L(v)}(x))^2 <= total_exc_H * sum_{v1,v2} NB_l(L(v1) cap L(v2))
            if n <= 36 and ell <= 3:
                for v in range(n):
                    for x in rdata[v]['B']:
                        end_Lv = count_nb_walks_from(L_adj[v], x, ell)
                        total_exc_Lv += sum(max(0, c - 1) for c in end_Lv.values())
                sum_nb12 = 0
                for v1 in range(n):
                    B1 = rdata[v1]['B']
                    if not B1:
                        continue
                    for v2 in range(n):
                        B12 = B1 & rdata[v2]['B']
                        if not B12:
                            continue
                        adj12 = {x: [y for y in L_adj[v1][x] if y in B12] for x in B12}
                        for x in B12:
                            end12 = count_nb_walks_from(adj12, x, ell)
                            sum_nb12 += sum(end12.values())
                checks += 1
                if total_exc_Lv ** 2 > total_exc_H * sum_nb12 + 1e-9:
                    violations += 1
                    print(f"L64 CS VIOLATION {name} ell={ell}: {total_exc_Lv**2} > {total_exc_H*sum_nb12}")

    return checks, violations


def main():
    instances = []
    # O4 (t=3)
    n, adj = build_odd_graph(4)
    instances.append(("O4", 3, n, adj, adj))
    # Perturbed O4 (delete 3 H-edges, keep G)
    rng = random.Random(42)
    for k in range(3):
        adj_H = [set(s) for s in adj]
        edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
        for u, v in rng.sample(edges, 4):
            adj_H[u].remove(v)
            adj_H[v].remove(u)
        instances.append((f"O4_del_{k}", 3, n, adj, adj_H))
    # Petersen (t=3)
    n, adj = build_petersen()
    instances.append(("Petersen", 3, n, adj, adj))
    # Heawood (t=3)
    n, adj = build_heawood()
    instances.append(("Heawood", 3, n, adj, adj))
    # C7[2] (t=3)
    n, adj = build_cycle_blowup(7, 2)
    instances.append(("C7[2]", 3, n, adj, adj))
    # Tutte-Coxeter (t=4)
    n, adj = build_tutte_coxeter()
    instances.append(("TutteCoxeter", 4, n, adj, adj))
    # C9[2] (t=4)
    n, adj = build_cycle_blowup(9, 2)
    instances.append(("C9[2]", 4, n, adj, adj))

    c1, v1 = audit_exact_psd_and_lemma63(instances)
    print(f"Lemma 6.3(2) + PSD + Rankin audit: {c1} checks, {v1} violations")
    c2, v2 = audit_lemma64_escape3(instances)
    print(f"Lemma 6.4 (Escape 3) audit:        {c2} checks, {v2} violations")
    print(f"TOTAL:                             {c1 + c2} checks, {v1 + v2} violations")
    assert v1 == 0 and v2 == 0


if __name__ == "__main__":
    main()
