#!/usr/bin/env python3
"""Exact + numerical audit of E934-18 Lemmas 5.2 (tightened), 6.1 (Robust Step 1),
6.2 (Truncated Parent-Ancestor Identity), and 6.3 (Twin-Killing Step 2 / Holder)
on real t-strong cliques (O_4, Heawood, Petersen, and perturbed O_4 with H-deletions
and shortcut G-edges), using balanced sets B(v0), B(u)."""

from collections import deque
from itertools import combinations
import numpy as np

def bfs_dists(adj, n):
    dist = np.full((n, n), 999, dtype=int)
    for s in range(n):
        dist[s, s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = dist[s, u] + 1
            for v in adj[u]:
                if dist[s, v] > du:
                    dist[s, v] = du
                    q.append(v)
    return dist

def build_O4():
    # Odd graph O_4: 35 vertices = 3-subsets of {0..6}, edge iff disjoint
    verts = list(combinations(range(7), 3))
    n = len(verts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i + 1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j)
                adj[j].append(i)
    return n, adj

def build_petersen():
    verts = list(combinations(range(5), 2))
    n = len(verts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i + 1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j)
                adj[j].append(i)
    return n, adj

def build_heawood():
    # PG(2,2) incidence graph: 14 vertices, 3-regular, girth 6
    lines = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
    n = 14
    adj = [[] for _ in range(n)]
    for li, pts in enumerate(lines):
        for p in pts:
            adj[p].append(7 + li)
            adj[7 + li].append(p)
    return n, adj

def is_t_strong_clique(distG, H_edges, t):
    for i in range(len(H_edges)):
        u1, v1 = H_edges[i]
        for j in range(i + 1, len(H_edges)):
            u2, v2 = H_edges[j]
            if min(distG[u1, u2], distG[u1, v2], distG[v1, u2], distG[v1, v2]) >= t:
                return False
    return True

def rooted_objects(n, adjG, adjH, distG, v, t, eta1=1/6):
    # A_k(v), w_v, m_v, q_v, s_v, S_v, B(v)
    S_set = {x for x in range(n) if len(adjH[x]) > 0}
    J = max(len(adjH[x]) for x in range(n))
    U = list(adjH[v])
    j = len(U)
    # Levels A_k: reachable from U via shortest paths
    # A_1 = U; A_k = {x in N_k(v) : exists y in A_{k-1} with xy in E(G)}
    w = np.zeros(n, dtype=int)
    A = [set() for _ in range(t + 1)]
    A[0] = {v}
    A[1] = set(U)
    for u in U:
        w[u] = 1
    for k in range(2, t + 1):
        for x in range(n):
            if distG[v, x] == k:
                s = sum(w[y] for y in adjG[x] if y in A[k - 1])
                if s > 0:
                    A[k].add(x)
                    w[x] = s
    At_prime = A[t] & S_set
    m = np.zeros(n, dtype=int)
    q = np.zeros(n, dtype=int)
    s_rem = np.zeros(n, dtype=int)
    S_anc = {}
    for x in At_prime:
        m[x] = sum(1 for y in adjH[x] if y in A[t - 1])
        q[x] = sum(1 for y in adjH[x] if y in At_prime)
        s_rem[x] = J - m[x] - q[x]
        S_anc[x] = {u for u in U if distG[u, x] == t - 1}
    lo = (0.5 - eta1) * j - 1e-12
    hi = (0.5 + eta1) * j + 1e-12
    # B(v): endpoints of balanced E'-edges
    B = set()
    for x in At_prime:
        if lo <= w[x] <= hi and lo <= m[x] <= hi:
            for y in adjH[x]:
                if y in At_prime and lo <= w[y] <= hi and lo <= m[y] <= hi:
                    B.add(x)
                    B.add(y)
    return {
        'U': U, 'j': j, 'J': J, 'A': A, 'At_prime': At_prime,
        'w': w, 'm': m, 'q': q, 's': s_rem, 'S_anc': S_anc, 'B': B,
        'S_set': S_set
    }

def audit_instance(name, n, adjG, adjH, t):
    distG = bfs_dists(adjG, n)
    H_edges = [(u, v) for u in range(n) for v in adjH[u] if u < v]
    assert is_t_strong_clique(distG, H_edges, t), f"{name} not t-strong clique!"
    Delta = max(len(adjG[x]) for x in range(n))
    objs = {v: rooted_objects(n, adjG, adjH, distG, v, t) for v in range(n) if len(adjH[v]) > 0}

    checks = {'L52_tight': 0, 'L62_pa_exact': 0, 'L62_pa_trunc': 0, 'L61_DK': 0, 'L63_CS': 0}
    viols = {k: 0 for k in checks}

    for v0, ob0 in objs.items():
        B0 = ob0['B']
        if not B0:
            continue
        U0 = ob0['U']
        j0 = ob0['j']
        J = ob0['J']
        # Precompute f_x for x in B0
        u_idx = {u: idx for idx, u in enumerate(U0)}
        f0 = {}
        for x in B0:
            vec = np.array([1.0 if u in ob0['S_anc'][x] else -1.0 for u in U0])
            f0[x] = vec

        # --- Audit Lemma 5.2 tightened (g instead of 3g) ---
        for w in U0:
            if w not in objs:
                continue
            obw = objs[w]
            jw = obw['j']
            zeta_w = 1.0 - jw / Delta
            for z in obw['At_prime']:
                Ch = [x for x in adjH[z] if x in B0]
                nz = len(Ch)
                g_z = J - nz
                phi_w = sum(f0[x][u_idx[w]] for x in Ch)
                delta_w = obw['w'][z] - jw / 2.0
                wm_w = obw['w'][z] - obw['m'][z]
                s_w = obw['s'][z]
                bound = zeta_w * Delta + g_z + 2 * s_w + 2 * wm_w
                checks['L52_tight'] += 1
                if abs(phi_w - 2 * delta_w) > bound + 1e-9:
                    viols['L52_tight'] += 1

        # --- Audit Lemma 6.2 (Truncated Parent-Ancestor Identity) ---
        A_t1_1 = [z for z in ob0['A'][t - 1] if ob0['w'][z] == 1]
        pi_anc = {}
        for z in A_t1_1:
            ancs = [w for w in U0 if distG[w, z] == t - 2]
            assert len(ancs) == 1
            pi_anc[z] = ancs[0]
        for x in B0:
            a_x = np.zeros(j0, dtype=int)
            for z in adjH[x]:
                if z in pi_anc:
                    a_x[u_idx[pi_anc[z]]] += 1
            ind_S = np.array([1 if u in ob0['S_anc'][x] else 0 for u in U0], dtype=int)
            # Exact implication a_x(w) >= 1 => w in S(x)
            checks['L62_pa_exact'] += 1
            if np.any((a_x >= 1) & (ind_S == 0)):
                viols['L62_pa_exact'] += 1
            # Exact miss & excess bounds
            wm_x = ob0['w'][x] - ob0['m'][x]
            w_ge2_sum = sum(ob0['w'][z] - 1 for z in adjH[x] if z in ob0['A'][t - 1])
            miss_ub = wm_x + w_ge2_sum
            def_x = ob0['w'][x] - len(ob0['S_anc'][x])
            misses = int(np.sum(np.maximum(0, ind_S - a_x)))
            excess = int(np.sum(np.maximum(0, a_x - ind_S)))
            checks['L62_pa_trunc'] += 1
            if misses > miss_ub or excess > def_x + miss_ub:
                viols['L62_pa_trunc'] += 1

        # --- Audit Lemma 6.1 (Robust Step 1) and Lemma 6.3 (Twin-killing CS) ---
        for u in U0:
            if u not in objs:
                continue
            obu = objs[u]
            Bu = obu['B']
            if not Bu:
                continue
            Wu = [w for w in obu['U'] if w != v0]
            if not Wu:
                continue
            wu_idx = {w: idx for idx, w in enumerate(Wu)}
            Xu = [x for x in B0 if distG[u, x] == t - 1]
            Y_both = [y for y in B0 if distG[u, y] != t - 1 and y in Bu]
            if len(Xu) < 2 or len(Y_both) < 2:
                continue
            # Clean fibers X_w
            fib_of = {}
            for x in Xu:
                hits = [w for w in Wu if distG[w, x] == t - 2]
                if len(hits) == 1:
                    fib_of[x] = hits[0]
            # Build B^{\le 1} on (Y_both, Xu)
            nY, nX, nW = len(Y_both), len(Xu), len(Wu)
            y_idx = {y: i for i, y in enumerate(Y_both)}
            x_idx = {x: i for i, x in enumerate(Xu)}
            B_le1 = np.zeros((nY, nX))
            H_tilde = np.zeros((nX, nW))
            for x in Xu:
                if x in fib_of:
                    H_tilde[x_idx[x], wu_idx[fib_of[x]]] = 1.0
            for y in Y_both:
                seen_w = set()
                for x in adjH[y]:
                    if x in x_idx:
                        if x in fib_of:
                            w = fib_of[x]
                            if w not in seen_w:
                                seen_w.add(w)
                                B_le1[y_idx[y], x_idx[x]] = 1.0
                        else:
                            B_le1[y_idx[y], x_idx[x]] = 1.0
            M_mat = B_le1 @ H_tilde
            S_mat = np.zeros((nY, nW))
            for y in Y_both:
                for w in obu['S_anc'][y]:
                    if w in wu_idx:
                        S_mat[y_idx[y], wu_idx[w]] = 1.0
            # Verify 0 <= M_mat <= S_mat
            assert np.all((M_mat >= -1e-9) & (M_mat <= S_mat + 1e-9))
            misses_u = float(np.sum(S_mat - M_mat))
            U_svd, svals, _ = np.linalg.svd(B_le1, full_matrices=False)
            # Pick nonnegative top left singular vector via Perron-Frobenius on B B^T
            evals, evecs = np.linalg.eigh(B_le1 @ B_le1.T)
            u1 = np.abs(evecs[:, -1:]) # nonnegative if irreducible, check sign:
            if np.linalg.norm(B_le1.T @ u1) < np.linalg.norm(B_le1.T @ evecs[:, -1:]) - 1e-9:
                # reducible case: take top eigvec with nonnegative entries via power iteration
                v_tmp = np.ones((nY, 1)) / np.sqrt(nY)
                for _ in range(50):
                    v_tmp = (B_le1 @ (B_le1.T @ v_tmp))
                    nrm = np.linalg.norm(v_tmp)
                    if nrm > 1e-12: v_tmp /= nrm
                u1 = v_tmp
            sigma2 = svals[1] if len(svals) > 1 else 0.0
            P1 = u1 @ u1.T
            # Use the actual rank-s spectral space of L(u) restricted to Y_both (s = min(3, nY-1))
            s = min(3, nY - 1)
            # Take top-s left singular vectors of S_mat
            Us, _, _ = np.linalg.svd(S_mat, full_matrices=False)
            V_u = np.column_stack([np.ones(nY), Us[:, :s]])
            Q_all, _ = np.linalg.qr(np.column_stack([u1, V_u]))
            P_span = Q_all @ Q_all.T
            Q = P_span - P1
            R = np.eye(nY) - P_span
            lhs_IP1 = float(np.sum(((np.eye(nY) - P1) @ S_mat)**2))
            rhs_IP1 = 2 * np.sqrt(2) * sigma2 * np.sqrt((s + 1) * nX * nY) + 2 * misses_u + float(np.sum((R @ S_mat)**2))
            checks['L61_DK'] += 1
            if lhs_IP1 > rhs_IP1 + 1e-7:
                viols['L61_DK'] += 1

            # --- Audit Lemma 6.3 Twin-killing CS on Z_u^{(1)} ---
            Zu1 = [z for z in A_t1_1 if z in Bu]
            if not Zu1:
                continue
            # Test with h_b = -round(mean f_y on Y_both)
            mean_fY = np.mean([f0[y] for y in Y_both], axis=0)
            h_b = np.where(mean_fY <= 0, 1.0, -1.0)
            Qb = {U0[idx] for idx in range(j0) if h_b[idx] == -1.0}
            Zu1_Q = [z for z in Zu1 if pi_anc[z] in Qb]
            if not Zu1_Q:
                continue
            # Truncated parents n_b^{\le 1}(x)
            n_b = np.zeros(len(Xu))
            for xi, x in enumerate(Xu):
                seen_w = set()
                for z in adjH[x]:
                    if z in Zu1_Q:
                        w = pi_anc[z]
                        if w not in seen_w:
                            seen_w.add(w)
                            n_b[xi] += 1.0
            E_b = float(np.sum(n_b))
            if E_b > 0:
                t_b = np.array([np.dot(h_b, f0[x]) / j0 for x in Xu])
                S_sz = np.array([len(ob0['S_anc'][x]) for x in Xu], dtype=float)
                rho_b = np.maximum(0.0, (S_sz - j0 / 2.0) / 2.0 + (len(Qb) - j0 / 2.0) / 2.0)
                delta_b = float(np.sum(n_b * (1.0 - t_b)) / E_b)
                delta_eff = delta_b + (4.0 / (j0 * E_b)) * float(np.sum(n_b * rho_b))
                mu_b = float(np.mean(t_b**2))
                lhs_63 = max(0.0, 1.0 - delta_b) * E_b
                rhs_63 = np.sqrt((j0 / 4.0) * delta_eff * E_b) * np.sqrt(len(Xu) * mu_b)
                checks['L63_CS'] += 1
                if lhs_63 > rhs_63 + 1e-7:
                    viols['L63_CS'] += 1
    return checks, viols

def run_all():
    tot_c, tot_v = {}, {}
    instances = []
    n, adj = build_O4()
    instances.append(('O4 (t=3)', n, adj, [list(a) for a in adj], 3))
    nH, adjH = build_heawood()
    instances.append(('Heawood (t=3)', nH, adjH, [list(a) for a in adjH], 3))
    nP, adjP = build_petersen()
    instances.append(('Petersen (t=3)', nP, adjP, [list(a) for a in adjP], 3))

    # Perturbed O4: random H-edge deletions and shortcut G-edges
    rng = np.random.default_rng(2026)
    edges_O4 = [(u, v) for u in range(n) for v in adj[u] if u < v]
    non_edges_O4 = [(u, v) for u in range(n) for v in range(u + 1, n) if v not in adj[u]]
    for k in range(10):
        adjG_p = [list(a) for a in adj]
        adjH_p = [list(a) for a in adj]
        # Delete 1..6 H-edges
        del_idx = rng.choice(len(edges_O4), size=rng.integers(1, 7), replace=False)
        for idx in del_idx:
            u, v = edges_O4[idx]
            adjH_p[u].remove(v)
            adjH_p[v].remove(u)
        # Add 0..2 shortcut G-edges (only preserving t-strong clique)
        add_idx = rng.choice(len(non_edges_O4), size=2, replace=False)
        for idx in add_idx:
            u, v = non_edges_O4[idx]
            adjG_p[u].append(v); adjG_p[v].append(u)
        instances.append((f'O4_pert_{k}', n, adjG_p, adjH_p, 3))

    for name, nv, aG, aH, t in instances:
        c, v = audit_instance(name, nv, aG, aH, t)
        for k_ in c:
            tot_c[k_] = tot_c.get(k_, 0) + c[k_]
            tot_v[k_] = tot_v.get(k_, 0) + v[k_]
    print("Audit summary across 13 real-graph instances (O4, Heawood, Petersen, 10 perturbed O4):")
    for k_ in tot_c:
        print(f"  {k_:15s}: {tot_c[k_]:6d} checks, {tot_v[k_]:2d} violations")
    print(f"  TOTAL          : {sum(tot_c.values()):6d} checks, {sum(tot_v.values()):2d} violations")

if __name__ == '__main__':
    run_all()
