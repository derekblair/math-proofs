#!/usr/bin/env python3
"""Independent coverage check of the W70 case trees (native, Neon review pending).
For p = 2..7 walks checks/w70tree_p{p}.pkl and verifies, WITHOUT using the generator's search code:
 (1) every internal node splits one unknown pair (b in {0,1}), so leaves partition all 2^21 assignments
     consistent with the path;
 (2) 'infeas' leaves: the (star) budget  F[P]max - 1 - F[X]min  is negative, i.e. no n satisfies
     n_P >= 6, n_X <= 5 (sorted), sum n >= 36 + |F|, n_i <= 5 + d_F(i)  -- checked by exact LP-free
     argument: (star) is implied by h1 + sum_{i in P} h2_i;
 (3) 'cyc' leaves: the cycle is simple in K_7, its known G/F steps give weight exactly 8, and some fixed
     order of its F-steps satisfies t+3 <= n at both ends of the t-th F-step for EVERY sorted integer
     vector n in the region (enumerated exhaustively: n_P = 6 is the worst case by monotonicity,
     X deficits nondecreasing with total <= budget).
Also counts leaves and compares with the Lean modules (number of `exact v*` and `omega` leaf lines)."""
import pickle, itertools, os, re, glob
HERE = os.path.dirname(os.path.abspath(__file__))
PAIRS = list(itertools.combinations(range(7), 2)); IDX = {e: i for i, e in enumerate(PAIRS)}
def key(a, b): return IDX[(min(a, b), max(a, b))]
def region(p, bits):
    FPmax = sum(1 for (a, b) in PAIRS if a < p and b < p and bits[key(a, b)] != 1)
    FXmin = sum(1 for (a, b) in PAIRS if a >= p and b >= p and bits[key(a, b)] == 0)
    B = FPmax - 1 - FXmin
    if B < 0: return None
    out = []
    for dv in itertools.product(range(6), repeat=7 - p):
        if list(dv) != sorted(dv) or sum(dv) > B: continue
        out.append([6] * p + [5 - d for d in dv])
    return out
tot = {'infeas': 0, 'cyc': 0}
def walk(t, bits, p):
    if t[0] == 'split':
        e = t[1]; assert bits[e] is None
        for v, sub in ((1, t[2]), (0, t[3])):
            bits[e] = v; walk(sub, bits, p); bits[e] = None
        return
    if t[0] == 'infeas':
        assert region(p, bits) is None, ('infeas wrong', p, bits); tot['infeas'] += 1; return
    assert t[0] == 'cyc', t[0]
    c = t[1]; L = len(c); assert len(set(c)) == L and 3 <= L
    st = [bits[key(c[i], c[(i + 1) % L])] for i in range(L)]
    assert all(s is not None for s in st)
    fpos = [i for i in range(L) if st[i] == 0]; assert L + len(fpos) == 8
    NV = region(p, bits); assert NV is not None
    ok = any(all(all(n[c[o[t_]]] >= t_ + 3 and n[c[(o[t_] + 1) % L]] >= t_ + 3 for t_ in range(len(o))) for n in NV)
             for o in itertools.permutations(fpos))
    assert ok, ('no order', p, c); tot['cyc'] += 1
for p in range(2, 8):
    walk(pickle.load(open(os.path.join(HERE, f'w70tree_p{p}.pkl'), 'rb')), [None] * 21, p)
print('tree leaves', tot, 'total', sum(tot.values()))
src = os.path.join(HERE, '..', 'lean', 'K4D11')
ex = om = 0
for f in glob.glob(os.path.join(src, 'W70P*_*.lean')):
    for line in open(f):
        s = line.strip().lstrip('· ').strip()
        if s.startswith('exact v'): ex += 1
        elif s == 'omega': om += 1
        if line.startswith('  have star'): om -= 1  # prelude `omega` proving (star)
print('lean leaves: exact v* =', ex, ' omega =', om)
assert ex == tot['cyc'] and om == tot['infeas']
print('W70 coverage OK (p = 0, 1 are excluded by w70_abs arithmetic; p >= 2 by the trees)')
