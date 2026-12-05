#!/usr/bin/env python3
"""emitdone.py FAM : (3,4) survivor family FAM -> vectors_FAM.json, emitB13 CertX jobs, and per-class Done modules
K4D9R.D.FAM.Q<id> proving `ClassDone q adj` (native, Neon review pending). Writes FAM_modules.txt (build order) and
FAM_done.json (entries: id, Lean adjacency, module).
Families: 8s, 9a (adjR of the class rows), 7s (L7 classes with e >= 16), 73 (adjS 7 L7[i] L3all[j], e_i + e_j in 16..23),
55 (adjS 5 L5[i] L5[j], ordered, e_i + e_j >= 16), 533 (K5 + K3 + K3 rows)."""
import sys, json, os, subprocess
from surv3 import D, REPS3, rows2cq, box
SRC = '/workspace/research/STRC6/k4d9/lean_probe/src'
HERE = os.path.dirname(os.path.abspath(__file__))
fam = sys.argv[1]
ec = lambda g: sum(bin(r).count('1') for r in g)
du = lambda a, b: a + [r << len(a) for r in b]
L3all = [[0, 0, 0], [0, 1, 0], [0, 1, 1], [0, 1, 3]]
ents = []   # (id, q, rows, adjLean, dataImports)
if fam in ('8s', '9a'):
    L = D['L'][fam]; q = 8 if fam == '8s' else 9; nm = 'L8s' if fam == '8s' else 'L9a'
    for j, g in enumerate(L): ents.append(('%d' % j, q, g, '(adjR (%s.getD %d []))' % (nm, j), ['K4D9Q.D.%s' % nm]))
elif fam == '7s':
    for i, g in enumerate(D['L']['7']):
        if ec(g) >= 16: ents.append(('%d' % i, 7, g, '(adjR (L7.getD %d []))' % i, ['K4D9Q.D.L7']))
elif fam == '73':
    for i, g in enumerate(D['L']['7']):
        for j, b in enumerate(L3all):
            if 16 <= ec(g) + ec(b) <= 23: ents.append(('%d_%d' % (i, j), 10, du(g, b), '(adjS 7 (L7.getD %d []) (L3all.getD %d []))' % (i, j), ['K4D9Q.D.L7']))
elif fam == '55':
    L5 = D['L']['5']
    for i, g in enumerate(L5):
        for j, b in enumerate(L5):
            if ec(g) + ec(b) >= 16: ents.append(('%d_%d' % (i, j), 10, du(g, b), '(adjS 5 (L5.getD %d []) (L5.getD %d []))' % (i, j), ['K4D9Q.D.L5']))
elif fam == '533':
    g = D['L']['533'][0]; ents.append(('0', 11, g, '(adjR K533)', []))
V = []
for (i, q, g, adj, imps) in ents:
    cq = rows2cq(g); E = len(cq)
    for gi, F in enumerate(REPS3):
        for m in box(F, 40 + len(F) - E):
            V.append({'Q': 'F%s_%s' % (fam, i), 'gi': gi, 'key': '%s/%s/F%d/%s' % (fam, i, gi, m), 'q': q, 'cq': cq, 'F': F, 'm': m})
json.dump(V, open(os.path.join(HERE, 'vectors_%s.json' % fam), 'w'))
print(fam, 'classes', len(ents), 'vectors', len(V), flush=True)
env = dict(os.environ, VFILE='vectors_%s.json' % fam, PFX='b13_%s' % fam)
subprocess.run(['python3', os.path.join(HERE, 'emitB13.py'), SRC, '0', str(len(V))], env=env, check=True)
order = open(os.path.join(HERE, 'b13_%s_modules_0_%d.txt' % (fam, len(V)))).read().split()
index = json.load(open(os.path.join(HERE, 'b13_%s_index_0_%d.json' % (fam, len(V)))))
r6 = json.load(open(os.path.join(HERE, 'b13_%s_r6_0_%d.json' % (fam, len(V)))))
r6keys = set()
if r6:   # CertX-open vectors: R6 certificates (emit6_3.py), closing module `.Final` with `not_hyp`
    tag = '_'.join(map(str, r6))
    if os.environ.get('R6PRE'):   # pre-emitted R6/R7 modules (scratch dir, same names): copy in after emitB13
        import shutil
        shutil.copytree(os.path.join(os.environ['R6PRE'], 'K4D9U3'), os.path.join(SRC, 'K4D9U3'), dirs_exist_ok=True)
    if not os.path.exists(os.path.join(HERE, 'b13_%s_r6index_%s.json' % (fam, tag))):   # else: pre-emitted (copied in)
        subprocess.run(['python3', os.path.join(HERE, 'emit6_3.py'), SRC, ','.join(map(str, r6))], env=env, check=True)
    order += open(os.path.join(HERE, 'b13_%s_r6mods_%s.txt' % (fam, tag))).read().split()
    i6 = json.load(open(os.path.join(HERE, 'b13_%s_r6index_%s.json' % (fam, tag))))
    index.update(i6); r6keys = set(i6)
lp = lambda ps: '[' + ', '.join('(%d, %d)' % tuple(p) for p in ps) + ']'
ln = lambda xs: '[' + ', '.join(str(x) for x in xs) + ']'
done = []
for (i, q, g, adj, imps) in ents:
    cq = rows2cq(g); E = len(cq); ns = 'K4D9R.D.F%s.Q%s' % (fam, i)
    vimps = []; body = ''
    cls6 = any(k.startswith('%s/%s/' % (fam, i)) for k in r6keys)
    for gi, F in enumerate(REPS3):
        ms = box(F, 40 + len(F) - E)
        body += '  · rw [show bx %d %d = %s by decide +kernel] at hm\n' % (gi, E, '[' + ', '.join(ln(m) for m in ms) + ']')
        if not ms:
            body += '    exact absurd hm List.not_mem_nil\n'; continue
        body += '    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm\n'
        body += '    rcases hm with %s\n' % ' | '.join('rfl' for _ in ms)
        for m in ms:
            key = '%s/%s/F%d/%s' % (fam, i, gi, m); mod = index[key]; vimps.append(mod)
            if key in r6keys: body += '    · exact fun V _ _ G C _ _ uu e => %s.not_hyp\n' % mod.rsplit('.', 1)[0]
            elif cls6: body += '    · exact fun V _ _ G C _ _ uu e => not_hyp_of_closed %s.closed\n' % mod.rsplit('.', 1)[0]
            else: body += '    · exact %s.closed\n' % mod.rsplit('.', 1)[0]
    s = 'module\n\n' + ''.join('public import %s\n' % x for x in ['K4D9R.Job', 'K4D9Q.D.L1'] + (['K4D9R.Job6'] if cls6 else []) + imps + sorted(set(vimps)))
    s += '\n/-! (3,4) survivor class %s/%s: ClassDone (generated by k4d9/nu3/q34/emitdone.py; native, Neon review pending). -/\n\n' % (fam, i)
    s += '@[expose] public section\nnamespace %s\nopen K4D9C3 K4D9U3 K4D9Q K4D9Q.D K4D9R\n\nuniverse u\n\n' % ns
    if fam == '533': s += 'def K533 : List Nat := %s\n\n' % ln(g)
    s += 'theorem done : ClassDone.{u} %d %s := by\n' % (q, adj)
    s += '  refine ⟨%s, by decide +kernel, by decide +kernel, ?_⟩\n' % lp(cq)
    s += '  rw [show ec %s %d = %d by decide +kernel]\n' % (adj, q, E)
    s += '  refine %s fun r hr m hm => ?_\n' % ('jobs_of6' if cls6 else 'jobs_of')
    s += '  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl\n' + body
    s += '\nend %s\nend\n' % ns
    p = os.path.join(SRC, *ns.split('.')) + '.lean'; os.makedirs(os.path.dirname(p), exist_ok=True)
    if not (os.path.exists(p) and open(p).read() == s): open(p, 'w').write(s)
    order.append(ns); done.append({'id': i, 'adj': adj, 'mod': ns, 'q': q, 'E': E})
open(os.path.join(HERE, '%s_modules.txt' % fam), 'w').write('\n'.join(order) + '\n')
json.dump(done, open(os.path.join(HERE, '%s_done.json' % fam), 'w'))
print(fam, 'modules', len(order))
