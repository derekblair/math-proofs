# Part 1 exact audits & model verification (E934-23, self-contained):
# 1. Exact check of the Cone-Overlap Cauchy-Schwarz inequality (Theorem 1.A) on real & greedy t-cliques.
# 2. Exact check of the sharpened PSD bound and exact Step 2 without triangle inequality.
# 3. Exact check of the zero-cancellation zeta_u identity for sum_{A_t^S} delta_u(x)^2 on real & greedy t-cliques.
# 4. Exact numerical comparison of M-old (NEON_E934_22 sec 3(c)2) vs M-rep (repaired collar model).

import math, random
from collections import deque
from fractions import Fraction as Fr
from itertools import combinations, product

cnt = {}
max_ratio = {}
stats = {}

def check_ok(name, cond, ratio=None, info=""):
    cnt[name] = cnt.get(name, 0) + 1
    if not cond:
        raise AssertionError(f"VIOLATION {name}: {info}")
    if ratio is not None:
        r = float(ratio)
        if name not in max_ratio or r > max_ratio[name]:
            max_ratio[name] = r

def all_pairs_dist(adj):
    n = len(adj)
    dist = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for w in adj[u]:
                if d[w] == -1:
                    d[w] = du
                    q.append(w)
        dist.append(d)
    return dist

def edges_of(adj):
    E = []
    for u, nbs in enumerate(adj):
        for v in nbs:
            if u < v:
                E.append((u, v))
    return E

def greedy_clique(adj, t, rng):
    d = all_pairs_dist(adj)
    E = edges_of(adj)
    rng.shuffle(E)
    H = []
    for u, v in E:
        ok = True
        for a, b in H:
            if min(d[u][a], d[u][b], d[v][a], d[v][b]) > t - 1:
                ok = False
                break
        if ok:
            H.append((u, v))
    return H

def rand_graph(n, D, p, rng):
    adj = [set() for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    rng.shuffle(pairs)
    for u, v in pairs:
        if len(adj[u]) < D and len(adj[v]) < D and rng.random() < p:
            adj[u].add(v)
            adj[v].add(u)
    return [sorted(s) for s in adj]

def build_O4():
    verts = list(combinations(range(7), 3))
    sets = [set(v) for v in verts]
    adj = [[] for _ in range(len(verts))]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if sets[i].isdisjoint(sets[j]):
                adj[i].append(j); adj[j].append(i)
    return adj

def build_petersen():
    verts = list(combinations(range(5), 2))
    sets = [set(v) for v in verts]
    adj = [[] for _ in range(len(verts))]
    for i in range(len(verts)):
        for j in range(i + 1, len(verts)):
            if sets[i].isdisjoint(sets[j]):
                adj[i].append(j); adj[j].append(i)
    return adj

def build_pg2_levi(q):
    def norm(v):
        for c in v:
            if c % q:
                inv = pow(c, q - 2, q); return tuple((x * inv) % q for x in v)
    pts = sorted({norm(v) for v in product(range(q), repeat=3) if any(v)})
    n_p = len(pts)
    adj = [[] for _ in range(2 * n_p)]
    for i, a in enumerate(pts):
        for j, b in enumerate(pts):
            if sum(x * y for x, y in zip(a, b)) % q == 0:
                adj[i].append(n_p + j); adj[n_p + j].append(i)
    return adj

def build_W2():
    pts = sorted({v for v in product((0, 1), repeat=4) if any(v)})
    pidx = {p: i for i, p in enumerate(pts)}
    def symp(a, b): return (a[0]*b[1] ^ a[1]*b[0] ^ a[2]*b[3] ^ a[3]*b[2])
    lines = set()
    for a, b in combinations(pts, 2):
        if symp(a, b) == 0:
            c = tuple(x ^ y for x, y in zip(a, b))
            lines.add(frozenset((pidx[a], pidx[b], pidx[c])))
    lines = sorted(lines, key=sorted)
    n_p = len(pts)
    adj = [[] for _ in range(n_p + len(lines))]
    for j, L in enumerate(lines):
        for i in L:
            adj[i].append(n_p + j); adj[n_p + j].append(i)
    return adj

def audit_instance(adj, H, t, rng, eta1=Fr(1, 6), eta0=Fr(1, 4)):
    n = len(adj)
    D = max((len(x) for x in adj), default=0)
    if D == 0 or not H:
        return
    d = all_pairs_dist(adj)
    S = sorted({u for e in H for u in e})
    S_set = set(S)
    H_adj = {v: set() for v in S}
    for a, b in H:
        H_adj[a].add(b); H_adj[b].add(a)

    # Precompute root objects: Ak, w, m, B, V1, comps
    roots = {}
    for u in S:
        Nu = H_adj[u]
        j = len(Nu)
        Ak = [set() for _ in range(t + 1)]
        Ak[0] = {u}; Ak[1] = set(Nu)
        for k in range(2, t + 1):
            for v in Ak[k - 1]:
                for nb in adj[v]:
                    if d[u][nb] == k:
                        Ak[k].add(nb)
        w_cnt = {u: 1}
        for k in range(1, t + 1):
            nxt = {}
            for v in Ak[k]:
                nxt[v] = 1 if k == 1 else sum(w_cnt.get(nb, 0) for nb in adj[v] if nb in Ak[k - 1])
            w_cnt = nxt
        At_S = Ak[t] & S_set
        w_At = {x: w_cnt[x] for x in At_S}
        m_At = {x: sum(1 for nb in H_adj[x] if nb in Ak[t - 1]) for x in At_S}
        # Window vertices: w, m in [(1/2 - eta1)j, (1/2 + eta1)j]
        lo = (Fr(1, 2) - eta1) * j
        hi = (Fr(1, 2) + eta1) * j
        Wwin = {x for x in At_S if lo <= w_At[x] <= hi and lo <= m_At[x] <= hi}
        # B = endpoints of H-edges with both ends in Wwin
        B = {x for x in Wwin if any(nb in Wwin for nb in H_adj[x])}
        # V1 = {x in B : m(x) >= (1/2 - eta0)D}
        V1 = {x for x in B if m_At[x] >= (Fr(1, 2) - eta0) * D}
        # Connected components of H[V1]
        vis = set(); comps = []
        for x in V1:
            if x in vis: continue
            comp = set(); q = deque([x]); vis.add(x)
            while q:
                cur = q.popleft(); comp.add(cur)
                for nb in H_adj[cur]:
                    if nb in V1 and nb not in vis:
                        vis.add(nb); q.append(nb)
            comps.append(comp)
        roots[u] = (Ak, w_At, m_At, B, V1, comps)

    # --- Audit 1: Cone-Overlap exact identity & CS ---
    for u in S:
        Ak, w_At, m_At, Bu, V1u, _ = roots[u]
        if not Bu:
            continue
        Nu = sorted(H_adj[u])
        ju = len(Nu)
        # P2[u2][y] = rising paths u2 -> y in Bu
        P2 = {}
        for u2 in Ak[2]:
            cur = {u2: 1}
            for k in range(2, t):
                nxt = {}
                for v, mult in cur.items():
                    for nb in adj[v]:
                        if nb in Ak[k + 1]:
                            nxt[nb] = nxt.get(nb, 0) + mult
                cur = nxt
            P2[u2] = {y: cur[y] for y in Bu if y in cur}

        Px = {}
        for x in Nu:
            pxy = {}
            for u2 in adj[x]:
                if u2 in P2:
                    for y, mult in P2[u2].items():
                        pxy[y] = pxy.get(y, 0) + mult
            Px[x] = pxy

        for y in Bu:
            wy = sum(Px[x].get(y, 0) for x in Nu)
            Sy = {x for x in Nu if d[x][y] == t - 1}
            check_ok("F1_w_exact", wy == w_At[y])
            if wy > len(Sy):
                stats["def>0"] = stats.get("def>0", 0) + 1
            for x in Nu:
                val = Px[x].get(y, 0)
                if x in Sy:
                    check_ok("F1_Px_pos", val >= 1)
                else:
                    check_ok("F1_Px_zero", val == 0)

        delta = {y: Fr(w_At[y]) - Fr(ju, 2) for y in Bu}
        for _ in range(3):
            Au = rng.sample(Nu, rng.randint(1, len(Nu)))
            Ox = {}
            for x in Au:
                cands = [z for z in H_adj[x] if z != u]
                Ox[x] = set(rng.sample(cands, rng.randint(0, len(cands)))) if cands else set()
            Su_direct = Fr(0)
            w_act = {y: 0 for y in Bu}
            for x in Au:
                for u2 in Ox[x]:
                    if d[u][u2] == 2 and u2 in P2:
                        sig = sum(P2[u2].get(y, 0) * delta[y] for y in Bu) / Fr(D**(t - 1))
                        Su_direct += sig
                        for y, mult in P2[u2].items():
                            w_act[y] += mult
            rhs_id = sum(w_act[y] * delta[y] for y in Bu)
            check_ok("Cone_id", Su_direct * Fr(D**(t - 1)) == rhs_id)
            sum_S2 = 0; sum_def2 = 0
            for y in Bu:
                s_cap = sum(1 for x in Au if d[x][y] == t - 1)
                def_y = w_At[y] - sum(1 for x in Nu if d[x][y] == t - 1)
                check_ok("Cone_pt", w_act[y] <= s_cap + def_y)
                sum_S2 += s_cap**2
                sum_def2 += def_y**2
            check_ok("Cone_S2", sum_S2 <= (len(Au)**2) * (D**(t - 1)),
                     ratio=Fr(sum_S2, (len(Au)**2) * (D**(t - 1))))
            sum_d2 = sum(delta[y]**2 for y in Bu)
            lhs_cs = (Su_direct * Fr(D**(t - 1)))**2
            rhs_cs = Fr(2 * (len(Au)**2) * (D**(t - 1)) + 2 * sum_def2) * sum_d2
            check_ok("Cone_CS", lhs_cs <= rhs_cs,
                     ratio=(lhs_cs / rhs_cs) if rhs_cs > 0 else 0)

    # --- Audit 2: Exact Step 2 without triangle inequality + PSD split ---
    for _ in range(3):
        R = {}
        for v in S:
            for K in roots[v][5]:
                if len(K) >= 2 and rng.random() < 0.6:
                    for x in K:
                        R.setdefault(x, set()).add(v)
        RB = {x: {v for v in R.get(x, ()) if v in roots[x][3]} for x in S}
        p = {x: Fr(len(RB[x]), 2 * (D**(t - 1))) for x in S}
        lhs_e = 0
        for a, b in H:
            if p[a] > p[b]:
                lhs_e += sum(1 if d[v][b] == t - 1 else -1 for v in RB[a]) - sum(1 if d[v][a] == t - 1 else -1 for v in RB[b])
            elif p[b] > p[a]:
                lhs_e += sum(1 if d[v][a] == t - 1 else -1 for v in RB[b]) - sum(1 if d[v][b] == t - 1 else -1 for v in RB[a])
        rhs_e = 0
        for x in S:
            if not RB[x]: continue
            for v in RB[x]:
                for y in H_adj[x]:
                    sxy = 1 if p[x] > p[y] else (-1 if p[x] < p[y] else 0)
                    rhs_e += sxy * (1 if d[v][y] == t - 1 else -1)
        check_ok("Step2_signed_id", lhs_e == rhs_e)
        # Also audit Truncated Step 2 (q_tau(x) = max(0, p(x) - 2*tau), dropping b not in U_tau!)
        max_p = max(p.values(), default=Fr(0))
        if max_p > 0:
            for frac in (Fr(1, 10), Fr(1, 4), Fr(2, 5)):
                tau = max_p * frac
                q = {x: max(Fr(0), p[x] - 2 * tau) for x in S}
                U_tau = {x for x in S if p[x] > tau}
                lhs_q = Fr(0)
                rhs_q = Fr(0)
                err_q = Fr(0)
                # Sum 2*D^{t-1} * (q(a) - q(b)) over directed edges (a,b) with q(a) > q(b)
                for a, b in H:
                    for u1, u2 in ((a, b), (b, a)):
                        if q[u1] > q[u2]:
                            lhs_q += 2 * (D**(t - 1)) * (q[u1] - q[u2])
                            ea = sum(1 for v in RB[u1] if (u2 not in roots[v][4] and d[v][u2] != t - 1) or (u2 in roots[v][4] and v not in RB[u2]))
                            eb = sum(1 for v in RB[u2] if (u1 not in roots[v][4] and d[v][u1] != t - 1) or (u1 in roots[v][4] and v not in RB[u1]))
                            err_q += 2 * (ea + eb)
                            # RHS: keep u1 (always in U_tau), keep u2 ONLY if u2 in U_tau!
                            check_ok("Trunc_u1_in_Utau", u1 in U_tau)
                            rhs_q += sum(1 if d[v][u2] == t - 1 else -1 for v in RB[u1])
                            if u2 in U_tau:
                                rhs_q -= sum(1 if d[v][u1] == t - 1 else -1 for v in RB[u2])
                check_ok("Trunc_Step2", lhs_q <= rhs_q + err_q)
        for x in S:
            Bx = roots[x][3]
            if not Bx: continue
            A = [y for y in H_adj[x] if p[x] > p[y]]
            Bset = [y for y in H_adj[x] if p[x] < p[y]]
            q_diff = q_A = q_B = 0
            for v in Bx:
                sa = sum(1 if d[v][y] == t - 1 else -1 for y in A)
                sb = sum(1 if d[v][y] == t - 1 else -1 for y in Bset)
                q_diff += (sa - sb)**2; q_A += sa**2; q_B += sb**2
            check_ok("PSD_split", q_diff <= 2 * q_A + 2 * q_B,
                     ratio=(Fr(q_diff, 2 * q_A + 2 * q_B) if (q_A + q_B) > 0 else 0))

    # --- Audit 3: Exact zero-cancellation zeta_u identity ---
    for u in S:
        Ak, w_At, m_At, _, _, _ = roots[u]
        j = len(H_adj[u])
        if j < D:
            stats["zeta>0"] = stats.get("zeta>0", 0) + 1
        V_le = {v for v in S if d[u][v] <= t - 2}
        A_tm1 = Ak[t - 1] & S_set
        R_tm1 = {v for v in S if d[u][v] == t - 1} - A_tm1
        A_t = Ak[t] & S_set
        R_t = {v for v in S if d[u][v] >= t} - A_t
        if R_tm1: stats["R_tm1>0"] = stats.get("R_tm1>0", 0) + 1
        if R_t: stats["R_t>0"] = stats.get("R_t>0", 0) + 1
        E0 = sum(1 for a, b in H if a in V_le or b in V_le)
        e_At = sum(1 for a, b in H if (a in A_tm1 and b in A_t) or (b in A_tm1 and a in A_t))
        e_Rt = sum(1 for a, b in H if (a in R_tm1 and b in A_t) or (b in R_tm1 and a in A_t))
        e_R_Rt = sum(1 for a, b in H if (a in R_tm1 and b in R_t) or (b in R_tm1 and a in R_t))
        e_tt = sum(1 for a, b in H if (a in A_t and b in A_t) or (a in A_t and b in R_t) or (b in A_t and a in R_t))
        e_RtRt = sum(1 for a, b in H if a in R_t and b in R_t)
        if j > 0:
            check_ok("Zeta_ERtRt_zero", e_RtRt == 0)
        Dp = D - 1
        rhs_L1 = Fr(len(H) - E0) - Fr((len(A_tm1) + len(R_tm1)) * Dp, 2) - Fr(e_At + e_Rt + e_R_Rt, 2)
        check_ok("Zeta_L1", Fr(e_tt) >= rhs_L1)
        delta_At = {x: Fr(w_At[x]) - Fr(j, 2) for x in A_t}
        r_At = {x: sum(1 for nb in H_adj[x] if nb in R_tm1) for x in A_t}
        Wt = sum(w_At.values())
        lhs_Z = sum(delta_At[x]**2 for x in A_t) + sum(r_At[x] * delta_At[x] for x in A_t)
        rhs_Z = (Fr(D - j) * Wt + Fr(j * e_At, 2) + Fr(j * j * len(A_t), 4)
                 - Fr(j) * (Fr(len(H) - E0) - Fr((len(A_tm1) + len(R_tm1)) * Dp, 2))
                 + Fr(j * e_R_Rt, 2) + sum((w_At[x] - m_At[x]) * w_At[x] for x in A_t))
        check_ok("Zeta_quad", lhs_Z <= rhs_Z, info=(u, lhs_Z, rhs_Z))

rng = random.Random(2026)
fams = [
    ("O4", build_O4(), 3),
    ("PG(2,2)", build_pg2_levi(2), 3),
    ("PG(2,3)", build_pg2_levi(3), 3),
    ("Petersen", build_petersen(), 3),
    ("W(2)", build_W2(), 4),
]
for nm, adj, t in fams:
    E = edges_of(adj)
    audit_instance(adj, E, t, rng)
    # Also test sub-clique (deleting 15% of H edges so zeta > 0, R_tm1 > 0, R_t > 0!)
    E_sub = [e for e in E if rng.random() > 0.15]
    audit_instance(adj, E_sub, t, rng)

for t in (3, 4):
    for _ in range(15):
        adj = rand_graph(rng.randint(12, 26), rng.randint(3, 5), rng.uniform(0.35, 0.9), rng)
        H = max((greedy_clique(adj, t, rng) for _ in range(4)), key=len)
        if len(H) >= 4:
            audit_instance(adj, H, t, rng)

print("=== Part 1 Exact Audits (t=3, 4) ===")
for k in sorted(cnt):
    mr = f", max_ratio={max_ratio[k]:.4f}" if k in max_ratio else ""
    print(f"  {k:20s}: {cnt[k]:6d} checks, 0 violations{mr}")
print("  Coverage stats:", stats)
print(f"TOTAL exact checks: {sum(cnt.values())}, 0 violations")

print("\n=== Part 1(b): Exact Evaluation of M-old vs M-rep (c=1/3 boundary) ===")
for t in (60, 120, 200):
    eps = 2.0**(-5 * t / 6)
    alpha = 2.0**(t / 3) * eps
    rho = 2.0**(2 * t / 3) * eps
    m = 2.0**(t / 3)
    p = alpha / rho  # 2^{-t/3}
    phi_U = 0.15
    Q_stilde = (phi_U**2) * alpha
    Q_max = 4 * (phi_U**2) * alpha
    C1_U = 4 * (phi_U**2) * alpha
    L1_sig = 2 * (phi_U**2) * alpha
    mold_ratio = (phi_U * p) / math.sqrt(eps)
    rho1 = 2 * phi_U * rho
    zeta_U = eps / rho
    zeta_V1 = 2 * (phi_U**2) * (eps / rho)
    Z_tot = rho * zeta_U + rho1 * zeta_V1
    cone_rhs_mrep = 0.5 * rho1 * math.sqrt(zeta_V1)
    phi_min_UV1 = 1.0 - (3.0 * (rho + rho1))**(1.0 / (t - 1))
    phi_UV1 = (0.5 * rho1) / (rho + rho1)
    print(f"  t={t:3d}, eps=2^(-5t/6)={eps:.3e}: alpha={alpha:.3e}, rho={rho:.3e}, p={p:.3e}")
    print(f"    Q_s~={Q_stilde:.3e}, Q_max=C1_U={Q_max:.3e}, L1(sigma)={L1_sig:.3e} (all Theta(2^(t/3)*eps))")
    print(f"    M-old VIOLATION (phi_U*p / sqrt(eps)): {mold_ratio:.3e} >> 1 (BLOWS UP as 2^(t/12)!)")
    print(f"    M-rep: rho1={rho1:.3e}, zeta_V1={zeta_V1:.3e}, Z_tot/eps={Z_tot/eps:.4f} (<< K3), "
          f"Q_s~/cone_RHS={Q_stilde/cone_rhs_mrep:.3f}, phi_UV1={phi_UV1:.4f} > phi_min={phi_min_UV1:.4f}")
