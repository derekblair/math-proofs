#!/usr/bin/env python3
"""emitpost.py — K4D9Q.D.L8s (8-vertex survivors) and K4D9Q.P8 (postOK over L8 for e in [16, 21]) (native, Neon review pending)."""
import json, os
from emitq import wit, lln, HDR, imp, ftr, wr, order
D = json.load(open('q34data.json'))
ns = 'K4D9Q.D'
wr('K4D9Q.D.L8s', HDR % (imp(['K4D9Q.Defs']), 'the 20 eight-vertex survivor classes (e in 16..18)', ns) + 'def L8s : List (List Nat) := %s\n\n' % lln(D['L']['8s']) + ftr(ns))
CH = 16
def chunked(tag, desc, imps, cond, n, extra_defs):
    """chunks K4D9Q.<tag>.C<k> proving cond j over List.range' (CH classes each), then K4D9Q.<tag> with the hchk form"""
    mods = []
    for k, a in enumerate(range(0, n, CH)):
        b = min(n, a + CH); ns = 'K4D9Q.%s.C%d' % (tag, k)
        s = HDR % (imp(imps), '%s, classes %d..%d' % (desc, a, b - 1), ns) + 'open K4D9Q.D\n\n'
        s += "theorem all : (List.range' %d %d).all (fun j => %s) = true := by decide +kernel\n\n" % (a, b - a, cond)
        wr(ns, s + ftr(ns)); mods.append((a, b, ns))
    return mods
W = D['W']['p8']
wpmod = 'K4D9Q.D.WP8'
wr(wpmod, HDR % (imp(['K4D9Q.Defs']), 'post witnesses for L8 (e in 16..21)', 'K4D9Q.D') +
   'def WP : List Wit := [%s]\n\n' % ', '.join('.disc 0' if w is None else wit([0, w]).split(', ', 1)[1][:-1] for w in W) + ftr('K4D9Q.D'))
def main(tag, desc, imps, cond, wexpr, lo, hi, cores, Ls, mods):
    ns = 'K4D9Q.%s' % tag
    s = HDR % (imp(imps + [m for _, _, m in mods]), desc, ns) + 'open K4D9Q.D\n\n'
    s += ("theorem rng_of {P : Nat → Bool} {a len j : Nat} (h : (List.range' a len).all P = true) (h1 : a ≤ j) (h2 : j < a + len) :\n"
          "    P j = true :=\n  List.all_eq_true.1 h j (List.mem_range'_1.2 ⟨h1, h2⟩)\n\n")
    s += 'theorem hchk : ∀ j < L8.length, ∃ w, postOK 8 %d %d %s %s (L8.getD j []) w = true := by\n' % (lo, hi, cores, Ls)
    s += '  intro j hj\n  have hl : L8.length = %d := by decide +kernel\n  refine ⟨%s, ?_⟩\n' % (len(W), wexpr)
    for i, (a, b, m) in enumerate(mods):
        if i < len(mods) - 1: s += '  by_cases h%d : j < %d\n  · exact rng_of (P := fun j => %s) %s.all (by omega) (by omega)\n' % (i, b, cond, m)
        else: s += '  exact rng_of (P := fun j => %s) %s.all (by omega) (by omega)\n' % (cond, m)
    wr(ns, s + '\n' + ftr(ns))
c1 = 'postOK 8 16 21 C56 L8s (L8.getD j []) (WP.getD j (.disc 0))'
i1 = ['K4D9Q.Post', 'K4D9Q.Cores', 'K4D9Q.D.L8', 'K4D9Q.D.L8s', wpmod]
m1 = chunked('P8', 'post-classification of L8 for e in [16, 21]', i1, c1, len(W), None)
main('P8', 'post-classification of L8 for e in [16, 21]: assembly', i1, c1, 'WP.getD j (.disc 0)', 16, 21, 'C56', 'L8s', m1)
c2 = 'postOK 8 22 23 C5 [] (L8.getD j []) (.disc 0)'
i2 = ['K4D9Q.Post', 'K4D9Q.Cores', 'K4D9Q.D.L8']
m2 = chunked('P8b', 'post-classification of L8 for e in [22, 23] (no class survives)', i2, c2, len(W), None)
main('P8b', 'post-classification of L8 for e in [22, 23]: assembly', i2, c2, '(.disc 0)', 22, 23, 'C5', '[]', m2)
order = ['K4D9Q.D.L8s', wpmod] + [m for _, _, m in m1] + ['K4D9Q.P8'] + [m for _, _, m in m2] + ['K4D9Q.P8b']
open('post_modules.txt', 'w').write('\n'.join(order) + '\n'); print(len(order), 'modules')
