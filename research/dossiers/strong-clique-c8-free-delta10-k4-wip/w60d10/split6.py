#!/usr/bin/env python3
"""Hand-split an over-cap generated K4D10X module Tk (native, Neon review pending): its FIRST theorem
`thm (H) (hyps) : False := by obtain ... := H; rcases hb i j with k | k; · A; · B` becomes thm_a (k = 0) in a new
module Tkp (importing Tk's old import) and thm_b (k = 1) + thm (combiner) + the rest in Tk (importing Tkp).
Original kept as w60d10/<Tk>.orig.lean. Usage: split6.py T87"""
import sys, re, os, shutil
D = '/workspace/research/STRC6/k4d10/lean/src/K4D10X'; W = '/workspace/research/STRC6/k4d10/w60d10'
m = sys.argv[1]; p = os.path.join(D, m + '.lean')
L = open(p).read().split('\n')
if not os.path.exists(os.path.join(W, m + '.orig.lean')): shutil.copy(p, os.path.join(W, m + '.orig.lean'))
i0 = next(i for i, l in enumerate(L) if l.startswith('theorem '))
i1 = next(i for i in range(i0 + 1, len(L)) if L[i].startswith('theorem ') or L[i] == 'end')
th = L[i0:i1]
while th and th[-1] == '': th.pop()
name = th[0].split()[1]
sig_end = next(i for i, l in enumerate(th) if l.rstrip().endswith(':= by'))
sig = th[:sig_end + 1]; body = th[sig_end + 1:]
assert body[0].lstrip().startswith('obtain'), body[0]
mr = re.match(r'  rcases hb (\d) (\d) with (k\d\d) \| k\d\d$', body[1]); assert mr, body[1]
a, b, kn = mr.groups()
bul = [i for i, l in enumerate(body) if l.startswith('  · ')]; assert len(bul) == 2 and bul[0] == 2, bul
def br(s, e): return [body[s].replace('  · ', '  ', 1)] + [l[2:] for l in body[s + 1:e]]
A = br(bul[0], bul[1]); B = br(bul[1], len(body))
hdrend = next(i for i, l in enumerate(L) if l.startswith('@[expose]'))
hdr = L[:hdrend + 1]
imp = next(i for i, l in enumerate(hdr) if l.startswith('public import'))
def mk(sfx, v, br_):
    s = [sig[0].replace(name, name + '_' + sfx, 1)] + sig[1:]
    s[-1] = s[-1].replace(' : False := by', ' (%s : b %s %s = %d) : False := by' % (kn, a, b, v))
    return s + [body[0]] + br_ + ['']
hp = hdr[:]; hp = [l.replace('`K4D10X.%s`' % m, '`K4D10X.%sp`' % m) for l in hp]
open(os.path.join(D, m + 'p.lean'), 'w').write('\n'.join(hp + [''] + mk('a', 0, A) + ['end', 'end K4D10X', '']))
args = ' '.join(re.findall(r'\((k\d\d) :', ' '.join(sig)))
comb = sig[:] + ['  rcases H.hb %s %s with %s | %s' % (a, b, kn, kn),
                 '  · exact %s_a H %s %s' % (name, args, kn), '  · exact %s_b H %s %s' % (name, args, kn), '']
hq = hdr[:]; hq[imp] = 'public import K4D10X.%sp' % m
open(p, 'w').write('\n'.join(hq + [''] + mk('b', 1, B) + comb + L[i1:]))
print('split', m, name, 'on', a, b, len(A), len(B))
