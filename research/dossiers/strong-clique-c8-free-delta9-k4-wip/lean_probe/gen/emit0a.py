#!/usr/bin/env python3
"""gate 0A rule-table emitter (native, Neon review pending).
Parses the per-orbit witness table of GATE0A.md, checks every witness against the closer hypotheses of
K4D9A.Defs (b = non-edge indicator incl. diagonal, cap = 2 + sum_j b[v][j], r = min(m) - 2), and emits
K4D9A/T/T<k>.lean modules (<= LIM leaves each): theorem `L<i> (n) (H : Cl9A B<i> n) (m <= n) : False`.
usage: emit0a.py GATE0A.md orbits141.json OUTDIR [LIM]"""
import json, re, sys, os
md, orb, out = sys.argv[1], sys.argv[2], sys.argv[3]
LIM = int(sys.argv[4]) if len(sys.argv) > 4 else 71
O = json.load(open(orb))
rows = {}
for line in open(md):
    m = re.match(r'^\| (\d+) \| (\d+) \| (\d+) \| (\d+) \| `\[([0-9, ]+)\]` \| \*\*CLOSED\*\* \| `(\w+)` \| 1 \| `(.*)` \|', line)
    if m: rows[int(m.group(1))] = (int(m.group(3)), [int(t) for t in m.group(5).split(',')], m.group(6), m.group(7))
assert len(rows) == 141, len(rows)
def lst(s): return [int(t) for t in s.replace(' ', '').split(',') if t]
def path(s):
    toks = s.split('-'); P = []
    for t in toks:
        P.append(('c', int(t[3:-1])) if t.startswith('[c:') else ('u', int(t)))
    return P
leaves = []; kinds = {}
for k in range(141):
    F, mm, rule, wit = rows[k]; o = O[k]
    assert o['F_id'] == F and o['m'] == mm, k
    E = {tuple(sorted(e)) for e in o['GU_edges']}
    b = [[0 if (min(i, j), max(i, j)) in E else 1 for j in range(7)] for i in range(7)]
    cap = [2 + sum(b[i]) for i in range(7)]
    assert cap == o['cap'], (k, cap, o['cap'])
    adj = lambda i, j: b[i][j] == 0 and i != j
    r = lambda i, j: max(0, min(mm[i], mm[j]) - 2)
    nd = lambda L: len(set(L)) == len(L)
    if rule == 'K13P':
        g = re.match(r'v=(\d+), u0=(\d+), L=\[([0-9, ]+)\]', wit); v, u0 = int(g.group(1)), int(g.group(2)); x, y, z = lst(g.group(3))
        R = [r(v, t) for t in (x, y, z)]
        assert nd([v, u0, x, y, z]) and all(adj(u0, t) and not adj(v, t) for t in (x, y, z)) and min(R) >= 3 and sum(R) > cap[v], k
        args = f"{u0} {x} {y} {z} {v} (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) {R[0]} {R[1]} {R[2]}" + " (by omega)" * 9 + " (by decide)"
        call = f"H.k13p {args}"
    elif rule == 'P3W':
        g = re.match(r'v=(\d+), T=\[([0-9, ]+)\]', wit); v = int(g.group(1)); T = lst(g.group(2))
        T.sort(key=lambda t: -r(v, t)); a, c, d = T; ra, rc, rd = r(v, a), r(v, c), r(v, d)
        assert nd([v, a, c, d]) and all(not adj(v, t) for t in T) and ra >= 4 and rc >= 3 and rd >= 3 and max(rc, rd) >= 4 and ra + rc > cap[v] and ra + rd > cap[v], k
        call = f"H.p3w {v} {a} {c} {d} (by decide) (by decide) (by decide) (by decide) {ra} {rc} {rd}" + " (by omega)" * 9 + " (by omega) (by decide) (by decide)"
    elif rule in ('P5_Pair', 'P5P4_Pair'):
        g = re.match(r'v=(\d+), \((\d+),(\d+)\), P5=([^,]+)(?:, P4=(.+))?$', wit)
        v, x, y = int(g.group(1)), int(g.group(2)), int(g.group(3)); P5 = path(g.group(4)); P4 = path(g.group(5)) if g.group(5) else None
        assert P5[0] == ('u', x) and P5[-1] == ('u', y) and not adj(v, x) and not adj(v, y), k
        if rule == 'P5P4_Pair':
            assert all(t == 'u' for t, _ in P5 + P4)
            if mm[y] < 3: x, y = y, x; P5 = P5[::-1]; P4 = P4[::-1]
            p = [t for _, t in P5]; q = [t for _, t in P4]
            assert p[0] == x and p[-1] == y and q[0] == x and q[-1] == y and len(p) == 5 and len(q) == 4
            assert nd([v] + p) and nd([v] + q) and all(adj(p[i], p[i + 1]) for i in range(4)) and all(adj(q[i], q[i + 1]) for i in range(3))
            assert mm[v] >= 2 and mm[x] >= 2 and mm[y] >= 3, k
            call = f"H.p54 {v} {x} {y} {p[1]} {p[2]} {p[3]} {q[1]} {q[2]}" + " (by decide)" * 11 + " (by omega)" * 3
        else:
            assert min(mm[v], mm[x], mm[y]) >= 3, k
            nc = sum(1 for t, _ in P5 if t == 'c')
            def conn_ok(Q):  # U-list and connector positions
                us = [t for tt, t in Q if tt == 'u']; return us
            if nc == 0:
                p = [t for _, t in P5]
                assert nd([v] + p) and all(adj(p[i], p[i + 1]) for i in range(4)), k
                call = f"H.p50 {v} {x} {y} {p[1]} {p[2]} {p[3]}" + " (by decide)" * 7 + " (by omega)" * 3
            elif nc == 1:
                ci = [i for i, (t, _) in enumerate(P5) if t == 'c'][0]
                if ci == 3: P5 = P5[::-1]; x, y = y, x; ci = 1
                us = [t for tt, t in P5 if tt == 'u']; assert len(us) == 4 and nd([v] + us)
                if ci == 1:
                    xx, pp, qq, yy = us; rr = r(xx, pp)
                    assert not adj(xx, pp) and adj(pp, qq) and adj(qq, yy) and rr >= 4, k
                    call = f"H.p51e {v} {xx} {yy} {pp} {qq}" + " (by decide)" * 6 + f" {rr}" + " (by omega)" * 6
                else:
                    assert ci == 2
                    xx, pp, qq, yy = us; rr = r(pp, qq)
                    assert adj(xx, pp) and not adj(pp, qq) and adj(qq, yy) and rr >= 4, k
                    call = f"H.p51m {v} {xx} {yy} {pp} {qq}" + " (by decide)" * 6 + f" {rr}" + " (by omega)" * 6
            else:
                assert nc == 2 and [t for t, _ in P5] == ['u', 'c', 'u', 'c', 'u'], k
                xx, pp, yy = [t for tt, t in P5 if tt == 'u']
                if r(xx, pp) > r(pp, yy): xx, yy = yy, xx
                r1, r2 = r(xx, pp), r(pp, yy)
                assert nd([v, xx, pp, yy]) and not adj(xx, pp) and not adj(pp, yy) and r1 >= 4 and r2 >= 5, k
                call = f"H.p52 {v} {xx} {yy} {pp}" + " (by decide)" * 5 + f" {r1} {r2}" + " (by omega)" * 9
            rule = rule + str(nc)
    elif rule == 'P4_Edge':
        g = re.match(r'e1=\((\d+),(\d+)\), e2=\((\d+),(\d+)\), P4=(.+)$', wit)
        e1 = (int(g.group(1)), int(g.group(2))); e2 = (int(g.group(3)), int(g.group(4))); P4 = [t for _, t in path(g.group(5))]
        a1, a2 = P4[0], P4[-1]; assert {a1, a2} == set(e2) or {a1, a2} == set(e1)
        vs = e1 if {a1, a2} == set(e2) else e2
        v1, v2 = (vs if not adj(vs[0], a1) and not adj(vs[1], a2) else vs[::-1])
        q1, q2 = P4[1], P4[2]
        assert nd([v1, v2, a1, q1, q2, a2]) and adj(v1, v2) and adj(a1, a2) and not adj(v1, a1) and not adj(v2, a2)
        assert adj(a1, q1) and adj(q1, q2) and adj(q2, a2) and min(mm[t] for t in (v1, v2, a1, a2)) >= 3 and max(mm[t] for t in (v1, v2, a1, a2)) >= 4, k
        call = f"H.p4e {v1} {v2} {a1} {a2} {q1} {q2}" + " (by decide)" * 8 + " (by omega)" * 4 + " (by omega)"
    else:
        raise SystemExit(f"unknown rule {rule}")
    kinds[rule] = kinds.get(rule, 0) + 1
    bm = "![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in b) + "]"
    hs = " ".join(f"(h{i} : {mm[i]} ≤ n {i})" for i in range(7))
    leaves.append(f"/-- orbit {k}: F = {F}, m = {mm}, {rule}: {wit} -/\ndef Bm{k} : B7 := {bm}\n\n"
                  f"theorem L{k} (n : Fin 7 → ℕ) (H : Cl9A Bm{k} n) {hs} : False :=\n  {call}\n")
os.makedirs(out, exist_ok=True)
mods = []
for t in range(0, len(leaves), LIM):
    name = f"T{t // LIM}"; mods.append(name)
    txt = ("module\n\npublic import K4D9A.Defs\n\n/-!\nK4D9A.T." + name + f" — gate 0A rule table, orbits {t}..{min(t + LIM, len(leaves)) - 1}"
           " of exp05/orbits141.json (native, Neon review pending; generated by gen/emit0a.py).\n-/\n\n"
           "@[expose] public section\nnamespace K4D9A.T\nopen K4D9A\n\n" + "\n".join(leaves[t:t + LIM]) + "\nend K4D9A.T\nend\n")
    open(os.path.join(out, name + ".lean"), "w").write(txt)
print("leaves", len(leaves), "modules", mods, "kinds", kinds)
