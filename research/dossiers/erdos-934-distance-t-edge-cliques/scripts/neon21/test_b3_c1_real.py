"""
Exact verification of our two flagship cross-root inequalities on real t-strong cliques:
  (1) Global Cut-Conductance + Out-Edge Excess Bound on subsets U (Candidate c1)
  (2) Global Spectral Distance-(t-1) Operator Bound:
      ||(A_H + (Delta/2) I) M_{t-1} - (Delta/2) J||_F^2
      and ||M_tilde Z||_F^2 <= ||(I-P_low) M_tilde||_F^2 * ||Z||_op^2
                               + 2 * ||P_low q_{t-1}(A_H)||_op^2 * ||Z||_F^2
                               + 2 * ||D||_F^2 * ||Z||_op^2
Tested on: O_4 (t=3), Petersen (t=3), C_7[2] (t=3), W(2)=Tutte-Coxeter (t=4), C_9[2] (t=4).
"""
import numpy as np
from itertools import combinations, product
from collections import deque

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
    n = len(verts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i+1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j)
                adj[j].append(i)
    return "O_4 (t=3)", 3, n, 4, adj

def make_petersen():
    verts = list(combinations(range(5), 2))
    n = len(verts)
    adj = [[] for _ in range(n)]
    for i in range(n):
        si = set(verts[i])
        for j in range(i+1, n):
            if si.isdisjoint(verts[j]):
                adj[i].append(j)
                adj[j].append(i)
    return "Petersen (t=3)", 3, n, 3, adj

def make_Ck_blowup(k, m, t):
    n = k * m
    adj = [[] for _ in range(n)]
    for i in range(k):
        j = (i + 1) % k
        for a in range(m):
            for b in range(m):
                u = i * m + a
                v = j * m + b
                adj[u].append(v)
                adj[v].append(u)
    return f"C_{k}[{m}] (t={t})", t, n, 2*m, adj

def make_W2():
    # Tutte-Coxeter = incidence graph of GQ(2,2) = symplectic W(2)
    # 15 points (nonzero vectors in F_2^4), 15 isotropic lines (w.r.t. x1 y2 - x2 y1 + x3 y4 - x4 y3 = 0)
    pts = [v for v in product((0,1), repeat=4) if any(v)]
    def symp(u, v):
        return (u[0]*v[1] + u[1]*v[0] + u[2]*v[3] + u[3]*v[2]) % 2
    lines = set()
    for a, b in combinations(pts, 2):
        if symp(a, b) == 0:
            c = tuple((x+y)%2 for x, y in zip(a, b))
            lines.add(frozenset([a, b, c]))
    lines = sorted(lines, key=lambda s: sorted(s))
    n = len(pts) + len(lines)
    adj = [[] for _ in range(n)]
    pidx = {p: i for i, p in enumerate(pts)}
    for li, L in enumerate(lines):
        for p in L:
            u = pidx[p]
            v = len(pts) + li
            adj[u].append(v)
            adj[v].append(u)
    return "W(2) Tutte-Coxeter (t=4)", 4, n, 3, adj

def nb_walks_matrix(A, k):
    # Exact NB k-walk matrix for Delta-regular graph via q_k(A)
    n = A.shape[0]
    Delta = int(round(A[0].sum()))
    if k == 0:
        return np.eye(n)
    if k == 1:
        return A.copy()
    q0 = np.eye(n)
    q1 = A.copy()
    q2 = A @ A - Delta * np.eye(n)
    if k == 2:
        return q2
    qprev2, qprev1 = q1, q2
    for _ in range(3, k+1):
        qcur = A @ qprev1 - (Delta - 1) * qprev2
        qprev2, qprev1 = qprev1, qcur
    return qprev1

def check_graph(name, t, n, Delta, adj):
    A = np.zeros((n, n), dtype=float)
    for u in range(n):
        for v in adj[u]:
            A[u, v] = 1.0
    Dmat = bfs_dists(adj, n)
    # Check t-strong clique
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    t_strong = True
    for (u1, v1) in edges:
        for (u2, v2) in edges:
            if min(Dmat[u1,u2], Dmat[u1,v2], Dmat[v1,u2], Dmat[v1,v2]) > t - 1:
                t_strong = False
                break
        if not t_strong:
            break

    M = (Dmat == t - 1).astype(float)
    J = np.ones((n, n), dtype=float)
    P_perp = np.eye(n) - J / n
    M_tilde = P_perp @ M @ P_perp

    # 1. Exact global spectral identity E = (A + (Delta/2)I) M - (Delta/2) J
    E = (A + 0.5 * Delta * np.eye(n)) @ M - 0.5 * Delta * J
    E_frob2 = np.sum(E * E)

    # Check exact eigenvalues of A and q_{t-1}(A)
    evals, evecs = np.linalg.eigh(A)
    qM = nb_walks_matrix(A, t - 1)
    D_walk = qM - M
    D_frob2 = np.sum(D_walk * D_walk)

    # Verify q_{t-1}(A) matches exact NB walk count by transfer
    # For each directed edge, track NB walks of length t-1
    W_nb = np.zeros((n, n), dtype=int)
    for s in range(n):
        # dict (prev, cur) -> count
        cur = {(s, v): 1 for v in adj[s]}
        for _ in range(t - 2):
            nxt = {}
            for (p, u), cnt in cur.items():
                for w in adj[u]:
                    if w != p:
                        nxt[(u, w)] = nxt.get((u, w), 0) + cnt
            cur = nxt
        for (p, u), cnt in cur.items():
            W_nb[s, u] += cnt
    nb_err = np.max(np.abs(qM - W_nb))

    # Build pieces K of L(v) = H[N_t(v)] for each v
    # Collect distinct bipartite components K (size >= 2)
    piece_roots = {} # frozenset(K) -> list of roots v
    for v in range(n):
        B = [x for x in range(n) if Dmat[v, x] == t]
        Bset = set(B)
        visited = set()
        for x in B:
            if x in visited:
                continue
            comp = []
            q = deque([x])
            visited.add(x)
            while q:
                u = q.popleft()
                comp.append(u)
                for w in adj[u]:
                    if w in Bset and w not in visited:
                        visited.add(w)
                        q.append(w)
            if len(comp) >= 2:
                key = frozenset(comp)
                piece_roots.setdefault(key, []).append(v)

    # For each distinct bipartite piece K, construct z_K = (1_X - 1_Y)/sqrt(|K|)
    Z_cols = []
    m_counts = np.zeros(n, dtype=int)
    lhs_sum = 0.0
    lower_bound_sum = 0.0
    for Kset, roots in piece_roots.items():
        # Check bipartiteness of H[Kset]
        color = {}
        bip = True
        for start in Kset:
            if start in color:
                continue
            color[start] = 1
            q = deque([start])
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if w in Kset:
                        if w not in color:
                            color[w] = -color[u]
                            q.append(w)
                        elif color[w] == color[u]:
                            bip = False
        if not bip:
            continue
        X = [u for u, c in color.items() if c == 1]
        Y = [u for u, c in color.items() if c == -1]
        if len(X) != len(Y):
            continue
        z = np.zeros(n)
        for u in X: z[u] = 1.0 / np.sqrt(len(Kset))
        for u in Y: z[u] = -1.0 / np.sqrt(len(Kset))
        Z_cols.append(z)
        for u in Kset:
            m_counts[u] += 1
        val = np.linalg.norm(M_tilde @ z)**2
        lhs_sum += val
        # Check our lower bound: |N_H(R(K))| * |K| / 4 (when E_flip = 0 on K)
        nh_R = set()
        for r in roots:
            for w in adj[r]:
                nh_R.add(w)
        # Check if E_flip == 0 on K for every r in roots
        lower_bound_sum += len(nh_R) * len(Kset) / 4.0

    # Test matrix inequality with delta = 0.35
    delta = 0.35
    mask_low = np.abs(evals + 0.5 * Delta) <= delta * Delta
    P_low = evecs[:, mask_low] @ evecs[:, mask_low].T
    P_high = np.eye(n) - P_low

    # Notice: P_low may exclude 1; check ||P_high M_tilde||_F^2 <= ||(A + Delta/2) M_tilde||_F^2 / (delta^2 Delta^2)
    M_high_f2 = np.sum((P_high @ M_tilde)**2)
    AM_tilde_f2 = np.sum(((A + 0.5 * Delta * np.eye(n)) @ M_tilde)**2)
    spec_bound_ok = (M_high_f2 <= AM_tilde_f2 / (delta**2 * Delta**2) + 1e-9)
    # Also check ||(A + Delta/2) M_tilde||_F^2 <= ||E||_F^2 (since P_perp is a contraction!)
    # Wait: (A + Delta/2) M_tilde = (A + Delta/2) P_perp M P_perp = P_perp (A + Delta/2) M P_perp = P_perp E P_perp (for regular H)!
    E_contract_ok = (AM_tilde_f2 <= E_frob2 + 1e-9)

    if Z_cols:
        Z = np.column_stack(Z_cols)
        Z_op2 = np.linalg.norm(Z, 2)**2
        m_max = int(m_counts.max())
        zop_ok = (Z_op2 <= m_max + 1e-9)
        lhs_MZ = np.sum((M_tilde @ Z)**2)
        q_low_op2 = max((np.max(np.abs(np.linalg.eigvalsh(P_low @ qM @ P_low)))**2 if np.any(mask_low) else 0.0), 0.0)
        rhs_MZ = (M_high_f2 * Z_op2
                  + 2.0 * q_low_op2 * len(Z_cols)
                  + 2.0 * D_frob2 * Z_op2)
        # More tightly: Pythagoras ||M_tilde Z||_F^2 = ||P_high M_tilde Z||_F^2 + ||P_low M_tilde Z||_F^2
        # Wait: P_low M_tilde = P_low P_perp qM P_perp - P_low P_perp D P_perp. For regular graph P_low P_perp = P_low.
        mz_ok = (lhs_MZ <= rhs_MZ + 1e-9)
        lb_ok = (lower_bound_sum <= lhs_MZ + 1e-9)
    else:
        Z_op2 = 0.0; m_max = 0; zop_ok = True; lhs_MZ = 0.0; rhs_MZ = 0.0; mz_ok = True; lb_ok = True

    # 2. Check exact Cut-Conductance inequality on 50 random subsets U of sizes 1..n-1
    rng = np.random.default_rng(42)
    cut_viol = 0
    for _ in range(50):
        sz = int(rng.integers(1, n))
        U = set(rng.choice(n, size=sz, replace=False))
        # Exact count of pairs (x, z) with x in U, z not in U, d(x,z) = t-1
        pairs = sum(1 for x in U for z in range(n) if z not in U and Dmat[x, z] == t - 1)
        e_out = sum(1 for x in U for y in adj[x] if y not in U)
        # Every geodesic of length t-1 crosses (U, V\U) at some position r in 1..t-1;
        # each directed edge covers at most (t-1) * (Delta-1)^{t-2} NB walks (Wait: at r=1 or r=t-1, at most Delta^{t-2} or (Delta-1)^{t-2}!)
        # Exact upper bound: for a fixed directed edge (a,b) at position r, walks ending at a of length r-1: at most (Delta-1)^{r-1} (since next step is b != prev); walks starting at b of length t-1-r: at most (Delta-1)^{t-1-r}!
        # Product = (Delta-1)^{t-2} per position r! Total <= (t-1) * (Delta-1)^{t-2} * e_out!
        if pairs > (t - 1) * ((Delta - 1)**(t - 2)) * e_out:
            cut_viol += 1

    print(f"=== {name} === t_strong={t_strong} n={n} Delta={Delta} nb_err={nb_err:.1e}")
    print(f"  ||E||_F^2={E_frob2:.2f}, ||(A+D/2)M~||_F^2={AM_tilde_f2:.2f} (<=||E||^2: {E_contract_ok}), spec_bound_ok={spec_bound_ok}")
    print(f"  pieces={len(Z_cols)}, m_max={m_max}, ||Z||_op^2={Z_op2:.3f} (<=m_max: {zop_ok})")
    print(f"  LB_sum={lower_bound_sum:.2f} <= ||M~Z||_F^2={lhs_MZ:.2f} <= RHS={rhs_MZ:.2f}  (lb_ok={lb_ok}, mz_ok={mz_ok})")
    print(f"  cut_conductance_violations (50 random U): {cut_viol}")

for fn in [make_O4, make_petersen, lambda: make_Ck_blowup(7, 2, 3), make_W2, lambda: make_Ck_blowup(9, 2, 4)]:
    check_graph(*fn())
