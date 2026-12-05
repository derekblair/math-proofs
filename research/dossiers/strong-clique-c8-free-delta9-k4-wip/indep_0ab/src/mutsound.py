# INDEP0AB mutsound.py -- mutation test of the soundness harness: weaken each rule's hypotheses (unsound variants)
# and check that the constructive concrete test (sound70 modes A/C) detects a ProofGap.
import sys, os, random, itertools, json
sys.path.insert(0, '.')
import rules70 as R
import sound70 as S
def weak_K13P(m, A, cap):
    for v, u0 in itertools.permutations(range(7), 2):
        for x, y, z in itertools.combinations([t for t in range(7) if t not in (v, u0)], 3):
            if not (A[u0][x] and A[u0][y] and A[u0][z]) or A[v][x] or A[v][y] or A[v][z]: continue
            cs = [R.cval(m, A, v, t) for t in (x, y, z)]
            if min(cs) >= 3 and sum(cs) >= cap[v] - 1: yield (v, u0, x, y, z)   # weakened: sum >= cap-1
def weak_P5(m, A, cap):
    for v in range(7):
        for x, y in itertools.combinations([t for t in range(7) if t != v], 2):
            if A[v][x] or A[v][y] or min(m[v], m[x], m[y]) < 3: continue
            p = R.find_path(m, A, cap, x, y, 5, 0, {v})                      # weakened: slack 0
            if p: yield (v, x, y, p)
def weak_P5b(m, A, cap):
    for v in range(7):
        for x, y in itertools.combinations([t for t in range(7) if t != v], 2):
            if A[v][x] or A[v][y] or min(m[x], m[y]) < 3 or m[v] < 1: continue   # weakened: m_v >= 1
            p = R.find_path(m, A, cap, x, y, 5, 3, {v})
            if p: yield (v, x, y, p)
def weak_P4E(m, A, cap):
    for v1, v2, a1, a2 in itertools.permutations(range(7), 4):
        if not A[v1][v2] or not A[a1][a2] or A[v1][a1] or A[v2][a2]: continue
        q = [m[v1], m[v2], m[a1], m[a2]]
        if min(q) < 3: continue                                             # weakened: no max >= 4
        p = R.find_path(m, A, cap, a1, a2, 4, 2, {v1, v2})
        if p: yield (v1, v2, a1, a2, p)
muts = {'K13P_sum>=cap-1': ('K13P', weak_K13P), 'P5_slack0': ('P5_Pair', weak_P5), 'P5_mv>=1': ('P5_Pair', weak_P5b), 'P4E_nomax4': ('P4_Edge', weak_P4E)}
orig = list(R.RULES)
out = {}
for name, (rn, f) in muts.items():
    R.RULES[:] = [(n, (f if n == rn else h), p) for n, h, p in orig]
    S.RULES = R.RULES
    gaps = 0
    for seed in range(40):
        S.PWW = 0.97
        st, g = S.modeA(seed, 150, 9); gaps += st['gaps']
        S.VENN2 = True
        st, g = S.modeC(seed, 150, 9); gaps += st['gaps']
    out[name] = gaps
    print(name, 'gaps detected:', gaps, flush=True)
print(json.dumps(out))
