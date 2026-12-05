#!/usr/bin/env python3
"""bldfam.py FAM LIST... : gated serial build of (3,4) family modules via c.sh (RESUME=1; one Lean at a time), with
automatic re-emission of over-cap (rc=99) CertX vector modules at a smaller part size CUT (100 -> 25 -> 6 -> 1)
(native, Neon review pending). Stops at the first other failure. Log lines: 'rc=N Module', 'reemit ...'."""
import sys, os, subprocess, json, re, time, shutil
HERE = os.path.dirname(os.path.abspath(__file__))
P = '/workspace/research/STRC6/k4d9/lean_probe'; SRC = P + '/src'
fam = sys.argv[1]; mods = []
for f in sys.argv[2:]: mods += open(f).read().split()
V = json.load(open(os.path.join(HERE, 'vectors_%s.json' % fam)))
env = dict(os.environ, NEED='1000', SETUP='1', SRC=SRC, ODIR='/workspace/research/STRC6/k4d9_olean', RESUME='1')
def build(m):
    out = subprocess.run(['/workspace/research/STRC6/k4d10/lean/c.sh', m], env=env, capture_output=True, text=True).stdout
    rc = None
    for ln in out.splitlines():
        if ln.startswith('VmHWM') : print(ln, flush=True)
        r = re.match(r'rc=(\d+) ', ln)
        if r: rc = int(r.group(1))
    if rc not in (0,): print(out[-3000:], flush=True)
    print('rc=%s %s' % (rc, m), flush=True); return rc
cuts = {}
def reemit(m):
    r = re.match(r'K4D9U3\.V\.(F[^.]+)\.(G\d+_\d+)\.', m)
    if not r: return None
    Q, tag = r.group(1), r.group(2)
    idx = [i for i, v in enumerate(V) if v['Q'] == Q and 'G%d_%s' % (v['gi'], ''.join(map(str, v['m']))) == tag]
    if len(idx) != 1: return None
    k = idx[0]; cut = {100: 25, 25: 6, 6: 1}.get(cuts.get(k, 100))
    if cut is None: return None
    cuts[k] = cut; pfx = 'b13re_%s_%d' % (fam, k)
    e2 = dict(os.environ, VFILE='vectors_%s.json' % fam, PFX=pfx, CUT=str(cut))
    tmp = os.path.join(HERE, 'reemit_tmp', pfx)   # emit to scratch first; copy into SRC only after the assert (Neon NIT)
    if os.path.isdir(tmp): shutil.rmtree(tmp)
    subprocess.run(['nice', '-n', '19', 'python3', os.path.join(HERE, 'emitB13.py'), tmp, str(k), str(k + 1)], env=e2, check=True, cwd=HERE)
    new = open(os.path.join(HERE, '%s_modules_%d_%d.txt' % (pfx, k, k + 1))).read().split()
    oldI = json.load(open(os.path.join(HERE, 'b13_%s_index_0_%d.json' % (fam, len(V)))))
    if V[k]['key'] not in oldI: print('no CertX index for', V[k]['key'], '(R6/R7 vector: re-emit manually via emit6_3 CUT)', flush=True); return None
    old = oldI[V[k]['key']]
    newi = json.load(open(os.path.join(HERE, '%s_index_%d_%d.json' % (pfx, k, k + 1))))[V[k]['key']]
    if old != newi:   # more Part modules -> more Comb modules: the closing theorem ns.closed keeps its name; retarget importers
        imps = [os.path.join(dp, fn) for dp, _, fns in os.walk(SRC + '/K4D9R/D') for fn in fns if fn.endswith('.lean')
                and ('public import %s\n' % old) in open(os.path.join(dp, fn)).read()]   # v2: rg -F cannot match the \n (retarget was a no-op)
        print('closing module changed', old, '->', newi, 'retarget', imps, flush=True)
        for f in imps:
            t = open(f).read(); open(f, 'w').write(t.replace('public import %s\n' % old, 'public import %s\n' % newi))
        oldI[V[k]['key']] = newi
        json.dump(oldI, open(os.path.join(HERE, 'b13_%s_index_0_%d.json' % (fam, len(V))), 'w'))
    shutil.copytree(tmp, SRC, dirs_exist_ok=True)
    print('reemit', V[k]['key'], 'CUT', cut, 'modules', len(new), flush=True)
    return [x for x in new if not x.endswith('.Pt')]
q = list(mods); i = 0; T0 = time.time()
while i < len(q):
    m = q[i]; rc = build(m)
    if rc == 0: i += 1; continue
    if rc in (99, 137):
        new = reemit(m)
        if new:
            q[i:i + 1] = new + [x for x in [m] if x not in new]; continue
    print('STOP at', m, 'rc', rc, 'after', round(time.time() - T0), 's', flush=True); sys.exit(1)
print('ALL OK', len(q), 'modules', round(time.time() - T0), 's', flush=True)
