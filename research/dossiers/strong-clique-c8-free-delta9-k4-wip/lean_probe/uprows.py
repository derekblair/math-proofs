#!/usr/bin/env python3
"""uprows.py M.Up: second-level over-cap fix (native, Neon review pending): re-prove `hup` of M.Up row by row: M.R0..R5
prove `hr<u> : rowF <es literal> u = <row u>` by decide +kernel; M.Up becomes `rw [upTab_rows, hes, hr0, …, hr5]`.
Inserts K4D9U6.UpRows and M.R0..R5 before M.Up in the b16 list. Exit 0 done, 2 already done."""
import sys, re, os
P = '/workspace/research/STRC6/k4d9/lean_probe'; B = '/workspace/research/STRC6/k4d9/w61d9/b16_modules_0_69.txt'
m = sys.argv[1]; assert m.endswith('.Up'); base = m[:-3]
d = os.path.join(P, 'src', *base.split('.')); fu = os.path.join(d, 'Up.lean'); s = open(fu).read()
if 'upTab_rows' in s: sys.exit(2)
es_s = open(os.path.join(d, 'Es.lean')).read()
ES = re.search(r'theorem hes : upEntries \[.*?\] \[[\d, ]*\] = (\[.*?\]) := by decide', es_s, re.S).group(1)
mt = re.search(r'theorem hup : upTab (\[.*?\]) (\[[\d, ]*\]) = (\[.*\]) := by\n', s, re.S)
RHS = mt.group(3)
rows = eval(RHS.replace('(', '[').replace(')', ']')); assert len(rows) == 6
imps = re.findall(r'^public import .*\n', s, re.M)
def hdr(extra, doc, ns): return 'module\n\n' + ''.join(imps) + extra + '\n/-! %s (k4d9/lean_probe/uprows.py; native, Neon review pending). -/\n\n@[expose] public section\nnamespace %s\nopen K4D9C6 K4D9U6\n\n' % (doc, ns)
lst = lambda x: '[' + ', '.join(lst(y) for y in x) + ']' if isinstance(x, list) else str(x)
mods = []
for u in range(6):
    t = hdr('public import K4D9U6.UpRows\n', 'row %d of `upTab` for %s' % (u, base), base) + 'theorem hr%d : rowF %s %d = %s := by decide +kernel\n\nend %s\nend\n' % (u, ES, u, lst(rows[u]), base)
    open(os.path.join(d, 'R%d.lean' % u), 'w').write(t); mods.append(base + '.R%d' % u)
imps2 = [x for x in imps]
up = 'module\n\n' + ''.join(imps2) + 'public import K4D9U6.UpRows\n' + ''.join('public import %s\n' % x for x in mods) + \
    '\n/-! `hup` of %s, row by row (k4d9/lean_probe/uprows.py; native, Neon review pending). -/\n\n@[expose] public section\nnamespace %s\nopen K4D9C6 K4D9U6\n\n' % (base, base) + \
    'theorem hup : upTab %s %s = %s := by\n  rw [upTab_rows, hes, hr0, hr1, hr2, hr3, hr4, hr5]\n\nend %s\nend\n' % (mt.group(1), mt.group(2), RHS, base)
open(fu + '.tmp', 'w').write(up); os.replace(fu + '.tmp', fu)
L = open(B).read().split()
for x in ['K4D9U6.UpRows'] + mods:
    if x not in L: L.insert(L.index(m), x)
open(B + '.tmp', 'w').write('\n'.join(L) + '\n'); os.replace(B + '.tmp', B)
print('rows', m)
