# INDEP0AB k13p_tight.py -- tight instances for K13P/P3W thresholds: N_W(v) of size exactly cap_v, R_x,R_y,R_z
# pairwise disjoint (or chosen overlaps) of sizes exactly c(v,t).  The true rules must never produce a ProofGap; the
# weakened K13P (sum >= cap - 1) must be caught.
import sys, random, itertools, json
sys.path.insert(0, '/workspace/research/STRC6/k4d9/indep_0ab/src')
import rules70 as R
import sound70 as S
def gen(rng, D):
    adj = [set() for _ in range(60)]
    v, u0, x, y, z = rng.sample(range(7), 5)
    for t in (x, y, z): adj[u0].add(t); adj[t].add(u0)
    for a, b in itertools.combinations(range(7), 2):
        if v in (a, b) and ({a, b} & {x, y, z}): continue
        if b in adj[a]: continue
        if rng.random() < 0.3: adj[a].add(b); adj[b].add(a)
    capv = D - len(adj[v] & set(range(7)))
    n = 7; NV = list(range(n, n + capv)); n += capv
    X = [set() for _ in range(7)]
    for w in NV: adj[v].add(w); adj[w].add(v); X[v].add(w)
    pool = list(NV); rng.shuffle(pool)
    r = capv // 3 + rng.choice([-1, 0, 0, 1])
    sizes = [max(3, r + rng.choice([0, 0, 1])) for _ in range(3)]
    i = 0
    for t, s in zip((x, y, z), sizes):
        for _ in range(s):
            if i < len(pool):
                w = pool[i]; i += 1
            else:
                w = rng.choice(pool)
            if len(adj[t]) < D: adj[t].add(w); adj[w].add(t); X[t].add(w)
    for t in range(7):
        k = 2 if t in (x, y, z) else rng.randint(0, 2)
        for _ in range(k):
            if len(adj[t]) >= D: break
            w = n; n += 1; adj[t].add(w); adj[w].add(t); X[t].add(w)
    adj = adj[:n]
    for _ in range(400):
        vv = S.sc_violations(adj, X)
        if not vv: break
        xx, a, yy, b = rng.choice(vv); adj[a].add(b); adj[b].add(a)
    else: return None
    if max(len(adj[q]) for q in range(n)) > D: return None
    return R.Inst(n, adj, X, D)
def run(N, seed, D, rules):
    S.RULES = rules; rng = random.Random(seed); st = {'inst': 0, 'gaps': 0, 'K13P_fires': 0}
    while st['inst'] < N:
        I = gen(rng, D)
        if I is None: continue
        st['inst'] += 1; m = [len(I.X[t]) for t in range(7)]
        try:
            sl = False
            for a, b in itertools.combinations(range(7), 2):
                if not I.adjU[a][b] and len(I.CN(a, b)) < R.cval(m, I.adjU, a, b):
                    sl = True; R.check_c8(I, S.sl_c8(I, a, b)); break
            if sl: continue
            for name, hyp, prove in rules:
                for h in hyp(m, I.adjU, I.cap):
                    if name == 'K13P': st['K13P_fires'] += 1
                    R.check_c8(I, prove(I, m, h))
        except R.ProofGap as e:
            st['gaps'] += 1
    return st
def weak_K13P(m, A, cap):
    for v, u0 in itertools.permutations(range(7), 2):
        for x, y, z in itertools.combinations([t for t in range(7) if t not in (v, u0)], 3):
            if not (A[u0][x] and A[u0][y] and A[u0][z]) or A[v][x] or A[v][y] or A[v][z]: continue
            cs = [R.cval(m, A, v, t) for t in (x, y, z)]
            if min(cs) >= 3 and sum(cs) >= cap[v] - 1: yield (v, u0, x, y, z)
true_rules = list(R.RULES)
weak = [(n, (weak_K13P if n == 'K13P' else h), p) for n, h, p in true_rules]
D = int(sys.argv[1]); N = int(sys.argv[2])
print(json.dumps({'D': D, 'true_rules': run(N, 1, D, true_rules), 'weak_K13P': run(N, 1, D, weak)}))
