# Independent exact checks (mine) of the load-bearing steps of Neon E934-21 Candidates C3 and C4 on true cliques
# (families of lemma51_audit), with piece families = random sets of components of L_1(v) (any size; the proofs never use smallness).
#  C4(2) pointwise: for an H-edge xu with x in U, u notin U, and v in R(x):  u notin V_1(v)  and  d_G(v,u) in {t-1, t}
#        => |R(x)| <= |{v: d(v,u)=t-1}| + |{v: u in A_t(v)\V_1(v)}|   (checked exactly, plus the summed form)
#  C3(2)  ||Z||_op^2 <= m_max ;  C3(3a) ||M Z||_F^2 >= (1/Delta) sum_j sum_{v in R(K_j)} sum_{w in N_H(v)} (M z_j)(w)^2
#  C3(4)  exact spectral split with max over the low band of |q_{t-1}(lambda)| (pure linear algebra, sanity)
import sys, random, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cprime_audit as C
from fractions import Fraction as Fr
LA, g = C.LA, C.g
cnt = {}; st = {}
def ok(n, c, info=''):
    cnt[n] = cnt.get(n, 0) + 1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def check(adj, H, t, rng, eta0=Fr(1, 4)):
    I = C.Inst(adj, H, t); D = I.Delta; S = I.S; d = I.dist
    roots = {v: I.root(v, eta0) for v in S}
    # strong-clique distance property used by C4(2)
    st['far_pairs'] = st.get('far_pairs', 0) + sum(1 for a in S for b in S if d[a][b] > t)
    for trial in range(6):
        fam = []                                   # (v, K) with K a component of L_1(v), |K|>=2
        for v in S:
            for K in roots[v].comps:
                if len(K) >= 2 and rng.random() < rng.choice([0.2, 0.5, 1.0]): fam.append((v, tuple(K)))
        if not fam: continue
        U = set(x for _, K in fam for x in K); R = {}
        for v, K in fam:
            for x in K: R.setdefault(x, set()).add(v)
        lhs = 0
        for x in U:
            for u in I.Hadj[x]:
                if u in U: continue
                for v in R[x]:
                    ok('C4_u_notin_V1', u not in roots[v].V1); ok('C4_dist>=t-1', d[v][u] >= t-1); st['C4_dist_t+1'] = st.get('C4_dist_t+1', 0) + (d[v][u] > t)
                n1 = sum(1 for v in S if d[v][u] == t-1); bad = sum(1 for v in S if d[v][u] >= t and u not in roots[v].V1)
                ok('C4_R_pointwise', len(R[x]) <= n1 + bad); lhs += max(0, len(R[x]) - n1)
        rhs = D*sum(sum(1 for u in S if d[v][u] >= t and u not in roots[v].V1) for v in S)
        ok('C4_summed', lhs <= rhs, (lhs, rhs))
        # C3
        idx = {x: i for i, x in enumerate(S)}; n = len(S)
        pieces = sorted(set(K for _, K in fam)); RK = {}
        for v, K in fam: RK.setdefault(K, set()).add(v)
        Z = np.zeros((n, 0)); cols = []
        for K in pieces:
            Ks = set(K); col = {K[0]: 0}; stk = [K[0]]; bip = True
            while stk:
                a = stk.pop()
                for b in roots[next(iter(RK[K]))].adjL1[a]:
                    if b not in col: col[b] = 1 - col[a]; stk.append(b)
                    elif col[b] == col[a]: bip = False
            z = np.zeros(n)
            for x in K: z[idx[x]] = (1 if col[x] == 0 else -1)/np.sqrt(len(K))
            cols.append(z)
        Z = np.array(cols).T
        mmax = max(sum(1 for K in pieces if x in K) for x in S)
        ok('C3_Zop', np.linalg.norm(Z, 2)**2 <= mmax*(1 + 1e-9))
        M = np.array([[1.0 if d[a][b] == t-1 else 0.0 for b in S] for a in S])
        MZ = M @ Z; lhsF = float((MZ**2).sum())
        low = sum((MZ[[idx[w] for w in I.Hadj[v]], jj]**2).sum() for jj, K in enumerate(pieces) for v in RK[K])/D
        ok('C3_lower_raw', lhsF >= low*(1 - 1e-9) - 1e-9, (lhsF, low))
        A = np.zeros((n, n))
        for a, b in I.E: A[idx[a], idx[b]] = A[idx[b], idx[a]] = 1
        def q(k, X):
            P0, P1 = np.eye(len(X)), X.copy()
            if k == 0: return P0
            P2 = X @ P1 - D*P0
            if k == 1: return P1
            for _ in range(k - 2): P0, P1, P2 = P1, P2, None; P2 = X @ P1 - (D - 1)*P0
            return P2 if k >= 2 else P1
        Q = q(t-1, A); Dm = Q - M; E = (A + D/2*np.eye(n)) @ M - D/2*np.ones((n, n))
        lam, V = np.linalg.eigh(A)
        for dl in (0.1, 0.25, 0.4):
            lowm = np.abs(lam + D/2) <= dl*D; Pl = V[:, lowm] @ V[:, lowm].T
            qmax = max([abs(np.polyval(np.poly1d([1]), 0))] + [0]) if False else None
            ql = np.array([q(t-1, np.array([[x]]))[0, 0] for x in lam[lowm]]) if lowm.any() else np.array([0.0])
            rhs3 = mmax*float((E**2).sum())/(dl*D)**2 + 2*float(np.max(ql**2))*Z.shape[1] + 2*mmax*float((Dm**2).sum())
            ok('C3_upper_exact', lhsF <= rhs3*(1 + 1e-9) + 1e-9, (lhsF, rhs3))
if __name__ == '__main__':
    seed, Nr, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); fam = LA.fams(t); k = 0
    for nm, adj in fam:
        if len(adj) <= 130: check(adj, list(g.edges_of(adj)), t, rng); k += 1
    for it in range(Nr):
        adj = LA.rand_graph(rng.randint(10, 30), rng.randint(3, 5), rng.uniform(.3, .95), rng)
        H = max((LA.greedy_clique(adj, t, rng) for _ in range(4)), key=len)
        if len(H) >= 3: check(adj, H, t, rng); k += 1
    print('cross-root C3/C4 check t', t, 'seed', seed, 'instances', k, 'checks', sum(cnt.values()), 'NO VIOLATION'); print(sorted(cnt.items())); print('stats', st)
