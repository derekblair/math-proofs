#!/usr/bin/env python3
"""gen9z.py [--only d0,k1,k2] OUTSRC : emit the Δ=9 9v base tree (GATE0B Stage 1, Mode A: early dense7) as Lean modules
K4D9Z.Surv (per-root labelled survivors) and K4D9Z.P.R<d0><k1><k2>[_j] (gen9lean.py layout: L = 400 weight, <= 100 leaves,
<= 90 ext references per chunk), plus K4D9Z.Roots (dispatch over the 120 roots) and build_list9.txt.
Trees come from neon_scripts/gate0b/gate0b.py generate_9v_base_tree(19, True) and are re-verified with verify_9v_base_tree
before emission (k4d9 gate 0C / build; native, Neon review pending)."""
import sys, os, pickle
sys.setrecursionlimit(100000)
sys.path.insert(0, '/workspace/research/STRC6/k4d9/neon_scripts/gate0b')
import gate0b as G
HERE = os.path.dirname(os.path.abspath(__file__))
a = sys.argv[1:]; ONLY = None
if a and a[0] == '--only': ONLY = tuple(map(int, a[1].split(','))); a = a[2:]
LEAN = os.path.abspath(a[0])
L = 400.0; MAXEXT = 90; LC_ = 12.0
PK = os.path.join(HERE, 'trees9.pkl')
if os.path.exists(PK):
    D = pickle.load(open(PK, 'rb'))
else:
    rt, ls, st, w, nm = G.generate_9v_base_tree(19, True)
    ok, info = G.verify_9v_base_tree(rt, ls, 19); assert ok, info
    D = {'roots': rt, 'survs': ls, 'stats': st, 'mods': nm}
    pickle.dump(D, open(PK, 'wb'))
print('stats', D['stats'], 'projected gen9 modules', D['mods'], flush=True)
def add(A, a, b): return G.nat_add(A, a, b)
def lst(x): return '[' + ','.join(map(str, x)) + ']'
# convert gate0b tree -> gen9 layout (inc/exc chain for the root pattern)
def conv(t):
    k = t[0]
    if k == 'forb': return ('F', list(t[1]), conv(t[2]))
    if k == 'split': return ('S', t[1], t[2], conv(t[3]), conv(t[4]))
    if k == 'deg': return ('deg', t[1], t[2])
    if k == 'sum': return tuple(['sum'])   # fresh object: node ids are used as keys
    if k == 'dense7': return ('d7', list(t[1]))
    if k == 'surv': return ('surv', t[1])
    raise ValueError(k)
roots = []
for r, t in D['roots']:
    ge, Pp, Pm = G.root_ge_pp_pm_9(*r)
    node = conv(t)
    for (x, y) in reversed(Pm): node = ('exc', x, y, node)
    for (x, y) in reversed(Pp): node = ('inc', x, y, node)
    roots.append((r, node))
# roots with 1 + k1 + k2 > d0 are infeasible (deg v1 = 1 + k1 + k2 > d0 = max degree): closed by the leaf .deg 0 1
have = {r for r, _ in roots}
for d0 in range(1, 9):
    for k1 in range(0, d0):
        for k2 in range(0, 9 - d0):
            r = (d0, k1, k2)
            if r in have: continue
            assert 1 + k1 + k2 > d0
            ge, Pp, Pm = G.root_ge_pp_pm_9(*r)
            A = 0; F = 0
            for (x, y) in Pp: A = add(A, x, y)
            for (x, y) in Pm: F = add(F, x, y)
            Dn0 = sum(1 for w in range(9) if w != 0 and not G.nat_has(F, 0, w)); c1 = sum(1 for w in range(9) if G.nat_has(A, 1, w))
            assert (0, 1) in ge and Dn0 < c1, r
            node = tuple(['deg', 0, 1])
            for (x, y) in reversed(Pm): node = ('exc', x, y, node)
            for (x, y) in reversed(Pp): node = ('inc', x, y, node)
            roots.append((r, node))
assert len(roots) == 120
roots.sort()
seen = set()
def uniq(t):
    assert id(t) not in seen; seen.add(id(t))
    for x in t[1:]:
        if isinstance(x, tuple) and x and isinstance(x[0], str): uniq(x)
for r, t in roots: uniq(t)
gsurv = D['survs']                     # list of (root, A)
rsurv = {}                             # root -> list of global idx
for i, (r, A) in enumerate(gsurv): rsurv.setdefault(r, []).append(i)
def weight(t):
    k = t[0]
    if k == 'F': return 0.1 + weight(t[2])
    if k in ('inc', 'exc'): return weight(t[3])
    if k == 'S': return weight(t[3]) + weight(t[4])
    return 1.0
def leaves(t):
    k = t[0]
    if k == 'F': return leaves(t[2])
    if k in ('inc', 'exc'): return leaves(t[3])
    if k == 'S': return leaves(t[3]) + leaves(t[4])
    return 1
WC = {}; LC = {}
def W(t):
    i = id(t)
    if i not in WC: WC[i] = weight(t); LC[i] = leaves(t)
    return WC[i]
def fits(t, thr): return W(t) <= thr and LC[id(t)] <= 100
def step(t, A, F):
    k = t[0]
    if k == 'F': return [(t[2], A, add(F, t[1][0], t[1][1]))]
    if k == 'inc': return [(t[3], add(A, t[1], t[2]), F)]
    if k == 'exc': return [(t[3], A, add(F, t[1], t[2]))]
    if k == 'S': return [(t[3], add(A, t[1], t[2]), F), (t[4], A, add(F, t[1], t[2]))]
    return []
def cuts(t, A, F, thr, top=True):
    if not top and fits(t, thr): return [(t, A, F)]
    out = []
    for c in step(t, A, F): out += cuts(*c, thr, False)
    return out
CUR = {}
def term(t, A, F, cutset, ext):
    if id(t) in cutset: ext.append((A, F)); return '.ext'
    k = t[0]
    if k == 'F':
        c = t[1]; return '(.forb %s %s)' % (lst(c), term(t[2], A, add(F, c[0], c[1]), cutset, ext))
    if k == 'inc': return '(.inc %d %d %s)' % (t[1], t[2], term(t[3], add(A, t[1], t[2]), F, cutset, ext))
    if k == 'exc': return '(.exc %d %d %s)' % (t[1], t[2], term(t[3], A, add(F, t[1], t[2]), cutset, ext))
    if k == 'S':
        a, b = t[1], t[2]
        return '(.split %d %d\n %s\n %s)' % (a, b, term(t[3], add(A, a, b), F, cutset, ext), term(t[4], A, add(F, a, b), cutset, ext))
    if k == 'sum': return '.sum'
    if k == 'deg': return '(.deg %d %d)' % (t[1], t[2])
    if k == 'd7': return '(.dense7 %s)' % lst(t[1])
    if k == 'surv':
        assert gsurv[t[1]][1] == A
        return '(.surv %d)' % CUR['loc'].index(t[1])
    raise ValueError(k)
WT = {}
def Wt(t, term_ids):
    key = (id(t), id(term_ids))
    if key in WT: return WT[key]
    if id(t) in term_ids: w = 1.0
    else:
        k = t[0]
        if k == 'F': w = 0.1 + Wt(t[2], term_ids)
        elif k in ('inc', 'exc'): w = Wt(t[3], term_ids)
        elif k == 'S': w = Wt(t[3], term_ids) + Wt(t[4], term_ids)
        else: w = 1.0
    WT[key] = w; return w
def cutsW(t, A, F, thr, term_ids, top=True):
    if not top and (id(t) in term_ids or Wt(t, term_ids) <= thr): return [(t, A, F)]
    out = []
    for c in step(t, A, F): out += cutsW(*c, thr, term_ids, False)
    return out
mods = []
def emit(r, t, A, F, name):
    rs = '%d %d %d' % r; sv = 'sv%d%d%d' % r
    thr = L
    if fits(t, L): cs = []
    else:
        while True:
            cs = cuts(t, A, F, thr)
            if len(cs) <= MAXEXT: break
            thr *= 3
    children = []; ref = {}
    for j, (c, cA, cF) in enumerate(cs):
        cn = '%s_%d' % (name, j); children.append(cn); emit(r, c, cA, cF, cn)
        ref[id(c)] = 'K4D9Z.P.%s.ok' % cn
    file_ids = dict(ref); chunks = []
    def chunk(t0, A0, F0):
        if Wt(t0, file_ids) <= LC_: cs0 = cutsW(t0, A0, F0, -1, file_ids)
        else:
            thr0 = LC_
            while True:
                cs0 = cutsW(t0, A0, F0, thr0, file_ids)
                if len(cs0) <= MAXEXT: break
                thr0 *= 3
        for (c, cA, cF) in cs0:
            if id(c) not in ref: chunk(c, cA, cF)
        nm = 'k%d' % len(chunks); chunks.append((nm, t0, A0, F0, cs0)); ref[id(t0)] = nm + '.ok'
    chunk(t, A, F)
    mn = 'K4D9Z.P.' + name
    s = 'module\n\npublic import K4D9Z.Surv\n' + ''.join('import K4D9Z.P.%s\n' % c for c in children)
    s += '\n/-! Δ=9 9v base tree part %s, root (d0,k1,k2) = (%s), %d chunks (native, Neon review pending; generated by k4d9/lean_probe/gen0b/gen9z.py) -/\n\n' % (name, rs, len(chunks))
    s += 'set_option maxRecDepth 100000\n@[expose] public section\nnamespace %s\nopen K4D9Z K4D10S.CS\n\n' % mn
    for (nm, t0, A0, F0, cs0) in chunks:
        cut = {id(c): j for j, (c, _, _) in enumerate(cs0)}
        ext = []; body = term(t0, A0, F0, cut, ext)
        exl = '[' + ', '.join('(%d, %d)' % e for e in ext) + ']'
        s += 'noncomputable def %s.t : T :=\n %s\n\n' % (nm, body)
        s += 'theorem %s.c : chk (geOf %s) (PpOf %s) (PmOf %s) %s %s %s.t %d %d = true := by decide +kernel\n\n' % (nm, rs, rs, rs, sv, exl, nm, A0, F0)
        s += 'theorem %s.ok (g : Nat → Nat → Bool) (hH : Hyps g (geOf %s) (PpOf %s) (PmOf %s)) (hI : Inv g %d %d) :\n    Res g %s :=\n' % (nm, rs, rs, rs, A0, F0, sv)
        hext = 'trivial'
        for (c, _, _) in reversed(cs0): hext = '⟨fun hI => %s g hH hI, %s⟩' % (ref[id(c)], hext)
        s += '  res_of_chk _ _ _ _ _ %s.t _ _ %s.c g hH %s hI\n\n' % (nm, nm, hext)
    s += 'theorem ok (g : Nat → Nat → Bool) (hH : Hyps g (geOf %s) (PpOf %s) (PmOf %s)) (hI : Inv g %d %d) :\n    Res g %s := %s g hH hI\n\n' % (rs, rs, rs, A, F, sv, ref[id(t)])
    s += 'end %s\nend\n' % mn
    p = os.path.join(LEAN, 'K4D9Z/P/%s.lean' % name)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    if not (os.path.exists(p) and open(p).read() == s): open(p, 'w').write(s)
    W(t); mods.append((mn, LC[id(t)], WC[id(t)], len(children)))
# survivors module
S = ('module\n\npublic import K4D9Z.Root\n\n/-! K4D9Z.Surv — labelled 9v survivors of the Δ=9 base tree, per root (d0,k1,k2), bit 16a+b = edge ab'
     ' (native, Neon review pending; generated by k4d9/lean_probe/gen0b/gen9z.py) -/\n\n@[expose] public section\nnamespace K4D9Z\n\n')
for r, t in roots:
    S += 'def sv%d%d%d : List Nat := [%s]\n' % (r + (', '.join(str(gsurv[i][1]) for i in rsurv.get(r, [])),))
S += '\nend K4D9Z\nend\n'
os.makedirs(os.path.join(LEAN, 'K4D9Z'), exist_ok=True)
open(os.path.join(LEAN, 'K4D9Z/Surv.lean'), 'w').write(S)
for r, t in roots:
    if ONLY and r != ONLY: continue
    CUR['loc'] = rsurv.get(r, [])
    emit(r, t, 0, 0, 'R%d%d%d' % r)
if not ONLY:
    rs = sorted(r for r, t in roots)
    def alts(v, xs):
        return ('(show %s by omega) with ' % ' ∨ '.join('%s = %d' % (v, x) for x in xs)) + ' | '.join('rfl' for x in xs)
    R = 'module\n\npublic import K4D9Z.Surv\n' + ''.join('import K4D9Z.P.R%d%d%d\n' % r for r in rs)
    R += '\n/-! K4D9Z.Roots — dispatch over the 120 root patterns (d0, k1, k2) of the Δ=9 9v base tree; `SV d0 k1 k2` is the\n'
    R += 'root\'s survivor list (native, Neon review pending; generated by k4d9/lean_probe/gen0b/gen9z.py). -/\n\n'
    R += '@[expose] public section\nnamespace K4D9Z\nopen K4D10S.CS\n\n'
    R += 'def SV (d0 k1 k2 : Nat) : List Nat :=\n'
    for r in rs: R += '  if (d0, k1, k2) = (%d, %d, %d) then sv%d%d%d else\n' % (r + r)
    R += '  []\n\n'
    R += 'theorem res_root (d0 k1 k2 : Nat) (h1 : 1 ≤ d0) (h8 : d0 ≤ 8) (hk1 : k1 + 1 ≤ d0) (hk2 : k2 + d0 ≤ 8)\n'
    R += '    (g : Nat → Nat → Bool) (hH : Hyps g (geOf d0 k1 k2) (PpOf d0 k1 k2) (PmOf d0 k1 k2)) : Res g (SV d0 k1 k2) := by\n'
    D0 = sorted({r[0] for r in rs})
    R += '  rcases ' + alts('d0', D0) + '\n'
    for d0 in D0:
        K1 = sorted({r[1] for r in rs if r[0] == d0})
        R += '  · rcases ' + alts('k1', K1) + '\n'
        for k1 in K1:
            K2 = sorted({r[2] for r in rs if r[:2] == (d0, k1)})
            R += '    · rcases ' + alts('k2', K2) + '\n'
            for k2 in K2: R += '      · exact K4D9Z.P.R%d%d%d.ok g hH (inv_zero g)\n' % (d0, k1, k2)
    R += '\nend K4D9Z\nend\n'
    rp = os.path.join(LEAN, 'K4D9Z/Roots.lean')
    if not (os.path.exists(rp) and open(rp).read() == R): open(rp, 'w').write(R)
with open(os.path.join(HERE, 'modules9%s.txt' % ('_only' if ONLY else '')), 'w') as f:
    for m in mods: f.write('%s %d %.1f %d\n' % m)
print('modules', len(mods), 'skeletons', sum(1 for m in mods if m[3]), 'max leaves', max(m[1] for m in mods))
