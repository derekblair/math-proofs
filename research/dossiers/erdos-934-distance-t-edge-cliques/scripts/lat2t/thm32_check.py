# Independent exact check (mine) of Neon E934-22 Theorem 3.2 step 2 (two-sided overlap cancellation) on true/greedy cliques:
#  for every H-edge ab and random families of L_1-components (pieces), with R(x) = roots whose chosen piece contains x,
#  R_B(x) = R(x) cap B(x)  (B(x) = balanced set in x's own frame), f_v^{(x)}(y) = +1 iff d(v,y) = t-1:
#  | [sum_{v in R_B(a)} f_v^(a)(b) - sum_{v in R_B(b)} f_v^(b)(a)] - [|R_B(a)| - |R_B(b)|] | <= 2(err(a,b) + err(b,a)),
#  err(a,b) = #{v in R_B(a): b notin V_1(v) and d(v,b) != t-1}  +  #{v in R_B(a): b in V_1(v), v notin R_B(b)}.
import sys, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cprime_audit as C
from fractions import Fraction as Fr
LA, g = C.LA, C.g
cnt = {}; st = {}
def ok(n, c, info=''):
    cnt[n] = cnt.get(n, 0) + 1
    if not c: raise AssertionError(f'{n} VIOLATED {info}')
def check(adj, H, t, rng, eta0=Fr(1, 4)):
    I = C.Inst(adj, H, t); S = I.S; d = I.dist
    roots = {v: I.root(v, eta0) for v in S}
    for trial in range(5):
        R = {}
        for v in S:
            for K in roots[v].comps:
                if len(K) >= 2 and rng.random() < 0.6:
                    for x in K: R.setdefault(x, set()).add(v)
        RB = {x: {v for v in R.get(x, ()) if v in roots[x].B} for x in S}
        for a, b in I.E:
            def side(a, b):
                s = sum(1 if d[v][b] == t-1 else -1 for v in RB[a])
                e = sum(1 for v in RB[a] if (b not in roots[v].V1 and d[v][b] != t-1) or (b in roots[v].V1 and v not in RB[b]))
                return s, e
            sa, ea = side(a, b); sb, eb = side(b, a)
            lhs = abs((sa - sb) - (len(RB[a]) - len(RB[b])))
            ok('T32_cancel', lhs <= 2*(ea + eb), (lhs, ea, eb)); st['nonzero'] = st.get('nonzero', 0) + (len(RB[a]) + len(RB[b]) > 0)
            st['err>0'] = st.get('err>0', 0) + (ea + eb > 0)
if __name__ == '__main__':
    seed, Nr, t = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = random.Random(seed); k = 0
    for nm, adj in LA.fams(t):
        if len(adj) <= 130: check(adj, list(g.edges_of(adj)), t, rng); k += 1
    for it in range(Nr):
        adj = LA.rand_graph(rng.randint(10, 30), rng.randint(3, 5), rng.uniform(.3, .95), rng)
        H = max((LA.greedy_clique(adj, t, rng) for _ in range(4)), key=len)
        if len(H) >= 3: check(adj, H, t, rng); k += 1
    print('Thm3.2 cancellation check t', t, 'seed', seed, 'instances', k, 'checks', sum(cnt.values()), 'NO VIOLATION', st)
