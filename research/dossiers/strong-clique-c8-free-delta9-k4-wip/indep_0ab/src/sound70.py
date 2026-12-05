# INDEP0AB sound70.py -- concrete soundness test of the five (7,0) rules.
# Mode A (constructive): random instances (U=7, W, C-edges U-W only, strong clique enforced by adding forced
#   G-edges, Delta <= D); for every hypothesis instantiation of every rule on m (m = n or random m <= n) the
#   paper proof is executed on the concrete sets and must output a genuine C8 (else ProofGap = FAIL).
# Mode B (C8-free): local search for C8-free instances with large sum n; no rule may fire on them.
import random, sys, json, itertools, time, os
PWW = float(os.environ.get('PWW', '0'))
VENN2 = os.environ.get('VENN2') == '1'
sys.path.insert(0, '.')
from rules70 import *

def has_c8(n, adj):
    for s in range(n):
        stack = [(s, 1 << s, s, 1)]
        while stack:
            cur, mask, first, ln = stack.pop()
            for y in adj[cur]:
                if y <= s: 
                    if y == s and ln == 8: return True
                    continue
                if mask >> y & 1: continue
                if ln == 8: continue
                if ln == 1 or True:
                    stack.append((y, mask | 1 << y, first, ln + 1))
    return False

def sc_violations(adj, X):
    out = []
    for x, y in itertools.combinations(range(7), 2):
        if y in adj[x]: continue
        for a in X[x]:
            for b in X[y]:
                if a == b: continue
                if b in adj[x] or a in adj[y] or b in adj[a]: continue
                out.append((x, a, y, b))
    return out

def gen_instance(rng, D):
    nW = rng.randint(5, 16); n = 7 + nW
    adj = [set() for _ in range(n)]
    p = rng.choice([0.2, 0.35, 0.5, 0.65, 0.8])
    for x, y in itertools.combinations(range(7), 2):
        if rng.random() < p: adj[x].add(y); adj[y].add(x)
    X = [set() for _ in range(7)]
    W = list(range(7, n))
    for x in range(7):
        capx = D - len(adj[x])
        hi = max(0, min(capx, nW)); k = rng.randint(0, hi) if rng.random() < 0.5 else max(0, hi - rng.randint(0, 2))
        for w in rng.sample(W, k):
            X[x].add(w); adj[x].add(w); adj[w].add(x)
    for _ in range(rng.randint(0, 6)):
        a, b = rng.sample(W, 2); adj[a].add(b); adj[b].add(a)
    for _ in range(200):
        v = sc_violations(adj, X)
        if not v: break
        x, a, y, b = rng.choice(v)
        opts = [(a, b), (x, b), (y, a)]
        u, w = (a, b) if rng.random() < PWW else rng.choice(opts)
        adj[u].add(w); adj[w].add(u)
    else:
        return None
    if sc_violations(adj, X): return None
    if max(len(adj[i]) for i in range(n)) > D: return None
    return Inst(n, adj, X, D)

def test_inst(I, m, stats):
    A, cap = I.adjU, I.cap
    fired = False
    for name, hyp, prove in RULES:
        for h in hyp(m, A, cap):
            fired = True
            stats[name] = stats.get(name, 0) + 1
            cyc = prove(I, m, h)
            check_c8(I, cyc)
            stats['verified'] = stats.get('verified', 0) + 1
    return fired

def modeA(seed, N, D):
    rng = random.Random(seed); stats = {'inst': 0, 'fired_inst': 0, 'gaps': 0}
    gaps = []
    t0 = time.time()
    while stats['inst'] < N:
        I = gen_instance(rng, D)
        if I is None: continue
        stats['inst'] += 1
        n_ = [len(I.X[x]) for x in range(7)]
        for trial in range(2):
            m = n_ if trial == 0 else [rng.randint(max(0, t - 2), t) for t in n_]
            # SL on concrete sets: when the SL bound fails, the SL proof itself must yield a C8 (constructively)
            slfail = False
            try:
                for x, y in itertools.combinations(range(7), 2):
                    if not I.adjU[x][y] and len(I.CN(x, y)) < cval(m, I.adjU, x, y):
                        slfail = True; check_c8(I, sl_c8(I, x, y)); stats['SL_c8'] = stats.get('SL_c8', 0) + 1
                if slfail: continue
                if test_inst(I, m, stats): stats['fired_inst'] += 1
            except ProofGap as e:
                stats['gaps'] += 1; gaps.append((str(e), [sorted(s) for s in I.adj], [sorted(s) for s in I.X], m))
    stats['sec'] = round(time.time() - t0, 1)
    return stats, gaps[:5]

def A_adj(I, x, y): return I.adjU[x][y]

def sl_c8(I, x, y):
    A = sorted(I.X[x] - I.NW[y]); B = sorted(I.X[y] - I.NW[x])
    if len(A) < 3 or len(B) < 3: raise ProofGap('SL: shortfall but |A|,|B| not both >= 3')
    a1, a2, a3 = A[:3]; b1, b2, b3 = B[:3]
    for a in (a1, a2, a3):
        for b in (b1, b2, b3):
            sc_forced(I, a, b)
    return [x, a1, b1, a2, b2, y, b3, a3]

def modeB(seed, N, D, steps=400):
    """local search for C8-free strong-clique instances; record max sum n; no rule may fire."""
    rng = random.Random(seed); stats = {'inst': 0, 'c8free_states': 0, 'fired_on_c8free': 0, 'max_sum_n': 0}
    bad = []
    while stats['inst'] < N:
        stats['inst'] += 1
        nW = rng.randint(8, 22); n = 7 + nW
        adj = [set() for _ in range(n)]
        p = rng.choice([0.3, 0.5, 0.7, 0.9])
        for x, y in itertools.combinations(range(7), 2):
            if rng.random() < p: adj[x].add(y); adj[y].add(x)
        if has_c8(n, adj): continue
        X = [set() for _ in range(7)]
        for it in range(steps):
            x = rng.randrange(7); w = rng.randrange(7, n)
            if w in X[x]: continue
            adj2 = [set(s) for s in adj]; X2 = [set(s) for s in X]
            X2[x].add(w); adj2[x].add(w); adj2[w].add(x)
            ok = True
            for _ in range(60):
                v = sc_violations(adj2, X2)
                if not v: break
                xx, a, yy, b = rng.choice(v)
                u, ww = rng.choice([(a, b), (xx, b), (yy, a)])
                adj2[u].add(ww); adj2[ww].add(u)
            else:
                ok = False
            if not ok or sc_violations(adj2, X2): continue
            if max(len(adj2[i]) for i in range(n)) > D: continue
            if has_c8(n, adj2): continue
            adj, X = adj2, X2
            I = Inst(n, adj, X, D)
            m = [len(X[t]) for t in range(7)]
            stats['c8free_states'] += 1
            stats['max_sum_n'] = max(stats['max_sum_n'], sum(m))
            f = fires(m, I.adjU, I.cap)
            if f:
                stats['fired_on_c8free'] += 1; bad.append((f, [sorted(s) for s in adj], [sorted(s) for s in X]))
    return stats, bad[:3]

if __name__ == '__main__':
    mode, seed, N, D = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    if mode == 'A': st, g = modeA(seed, N, D)
    elif mode == 'B': st, g = modeB(seed, N, D)
    else: st, g = None, None
    if st is not None: print(json.dumps(dict(mode=mode, seed=seed, D=D, stats=st, cases=CASES, examples=g)))

def gen_venn(rng, D):
    """targeted: v non-adjacent to x,y,z; N_W(v) of full size cap_v; R_t = CN(v,t) built from random Venn regions
    with small triple intersection; extra private C-neighbours; strong clique repaired by W-W edges (PWW)."""
    n = 7; adj = [set() for _ in range(40)]
    v, x, y, z = rng.sample(range(7), 4)
    others = [t for t in range(7) if t not in (v, x, y, z)]
    for a, b in itertools.combinations(range(7), 2):
        if v in (a, b) and ({a, b} & {x, y, z}): continue
        if VENN2 and {a, b} <= {x, y, z}: adj[a].add(b); adj[b].add(a); continue
        if rng.random() < rng.choice([0.3, 0.6, 0.9]): adj[a].add(b); adj[b].add(a)
    capv = D - len(adj[v] & set(range(7)))
    NV = list(range(7, 7 + capv)); n = 7 + capv
    X = [set() for _ in range(7)]
    for w in NV: adj[v].add(w); adj[w].add(v); X[v].add(w)
    tri = rng.choice([0, 0, 1, 2])
    pool = list(NV); rng.shuffle(pool)
    regions = {}
    T = pool[:tri]; rest = pool[tri:]
    for w in T:
        for t in (x, y, z): adj[t].add(w); adj[w].add(t); X[t].add(w)
    for w in rest:
        r = rng.random()
        mem = rng.choice([(x, y), (y, z), (x, z), (x,), (y,), (z,), ()] + ([(x, y), (y, z), (x, z)] * 2 if VENN2 else []))
        for t in mem:
            if len(adj[t]) < D: adj[t].add(w); adj[w].add(t); X[t].add(w)
    # private extra C-neighbours for all U vertices
    for t in range(7):
        k = 2 if (VENN2 and t in (x, y, z)) else rng.randint(0, 3)
        for _ in range(k):
            if len(adj[t]) >= D or n >= 39: break
            w = n; n += 1; adj[t].add(w); adj[w].add(t); X[t].add(w)
    adj = adj[:n]
    for _ in range(300):
        vv = sc_violations(adj, X)
        if not vv: break
        xx, a, yy, b = rng.choice(vv)
        u, w = (a, b) if rng.random() < 0.97 else rng.choice([(a, b), (xx, b), (yy, a)])
        adj[u].add(w); adj[w].add(u)
    else:
        return None
    if sc_violations(adj, X) or max(len(adj[i]) for i in range(n)) > D: return None
    return Inst(n, adj, X, D)

def modeC(seed, N, D):
    rng = random.Random(seed); stats = {'inst': 0, 'fired_inst': 0, 'gaps': 0}; gaps = []
    while stats['inst'] < N:
        I = gen_venn(rng, D)
        if I is None: continue
        stats['inst'] += 1
        m = [len(I.X[t]) for t in range(7)]
        try:
            slf = False
            for x, y in itertools.combinations(range(7), 2):
                if not I.adjU[x][y] and len(I.CN(x, y)) < cval(m, I.adjU, x, y):
                    slf = True; check_c8(I, sl_c8(I, x, y)); stats['SL_c8'] = stats.get('SL_c8', 0) + 1; break
            if slf: continue
            if test_inst(I, m, stats): stats['fired_inst'] += 1
        except ProofGap as e:
            stats['gaps'] += 1; gaps.append(str(e))
    return stats, gaps[:5]

if __name__ == '__main__' and sys.argv[1] == 'C':
    st, g = modeC(int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]))
    print(json.dumps(dict(mode='C', stats=st, cases=CASES, examples=g)))
