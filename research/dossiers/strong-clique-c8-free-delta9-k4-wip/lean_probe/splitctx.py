#!/usr/bin/env python3
"""splitctx.py M.X: over-cap fix for a b16 module M.X (Ctx or one-module Comb) containing `theorem hup` (native, Neon review pending). Moves `hup` into M.Up and proves it
there as `unfold upTab; rw [hes]; decide +kernel`, where M.Es proves `hes : upEntries F m = <literal>` by decide +kernel
(literal from a scratch #eval, ScratchB3/EvUp.lean, deleted afterwards). Names M.hup / M.hes keep the M namespace. Inserts
M.Es, M.Up before M.Ctx in the b16 list. Exit 0 if split, 2 if already split / no hup, 1 on failure."""
import sys, re, os, subprocess
P = '/workspace/research/STRC6/k4d9/lean_probe'; B = '/workspace/research/STRC6/k4d9/w61d9/b16_modules_0_69.txt'
m = sys.argv[1]; base = m.rsplit('.', 1)[0]
d = os.path.join(P, 'src', *base.split('.')); f = os.path.join(P, 'src', *m.split('.')) + '.lean'; s = open(f).read()
mt = re.search(r'^theorem hup : .*?\n(?=\n)', s, re.M | re.S)
if not mt or ('public import %s.Up\n' % base) in s: sys.exit(2)
fm = re.match(r'theorem hup : upTab (\[.*?\]) (\[[\d, ]*\]) = ', mt.group(0))
F, M = fm.group(1), fm.group(2)
ev = os.path.join(P, 'src/ScratchB3/EvUp.lean'); os.makedirs(os.path.dirname(ev), exist_ok=True)
open(ev, 'w').write('module\n\npublic meta import K4D9U6.Check\n\nopen K4D9C6 in\n#eval upEntries %s %s\n' % (F, M))
subprocess.run(['./devk_full.sh', 'ScratchB3.EvUp'], cwd=P, capture_output=True, text=True)
out = open('/tmp/K4D10/ScratchB3.EvUp.out').read()
os.remove(ev)
for ext in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig'):
    q = '/workspace/research/STRC6/k4d9_olean/ScratchB3/EvUp' + ext
    if os.path.exists(q): os.remove(q)
t = re.findall(r'\((\d+), (\d+), (\d+), (\d+)\)', out)
if 'error' in out or not (out.strip().startswith('[') or '[(' in out or out.strip().endswith('[]')):
    print('eval failed', out[:500]); sys.exit(1)
ES = '[' + ', '.join('(%s, %s, %s, %s)' % x for x in t) + ']'
imps = re.findall(r'^public import .*\n', s, re.M)
hdr = lambda doc: 'module\n\n' + ''.join(imps) + '%s\n/-! %s (k4d9/lean_probe/splitctx.py; native, Neon review pending). -/\n\n@[expose] public section\nnamespace %s\nopen K4D9C6 K4D9U6\n\n'
open(os.path.join(d, 'Es.lean'), 'w').write(hdr('') % ('', '`upEntries` of %s (over-cap split of `hup`; literal from #eval, checked by decide +kernel)' % base, base)
    + 'theorem hes : upEntries %s %s = %s := by decide +kernel\n\nend %s\nend\n' % (F, M, ES, base))
hup = mt.group(0).rstrip('\n')
assert hup.endswith(':= by decide +kernel')
hup = hup[:-len(':= by decide +kernel')] + ':= by\n  unfold upTab\n  rw [hes]\n  decide +kernel\n'
open(os.path.join(d, 'Up.lean'), 'w').write(hdr('') % ('public import %s.Es\n' % base, '`hup` of %s, split out for the memory cap' % m, base)
    + hup + '\nend %s\nend\n' % base)
s2 = s.replace(mt.group(0) + '\n', '').replace(imps[-1], imps[-1] + 'public import %s.Up\n' % base, 1)
open(f + '.tmp', 'w').write(s2); os.replace(f + '.tmp', f)
L = open(B).read().split()
for x in (base + '.Es', base + '.Up'):
    if x not in L: L.insert(L.index(m), x)
open(B + '.tmp', 'w').write('\n'.join(L) + '\n'); os.replace(B + '.tmp', B)
print('split', m, len(t), 'entries')
