#!/usr/bin/env python3
"""auto61.py: (6,1) Lean chain with automatic tree re-splitting (native, Neon review pending). Builds, one module at a time
via devk.sh (c.sh gate/flock, RESUME): K4D9U6 list, K4D9S (E<=1) list, then the W61 list (Bridge, K4D9T2/T3 trees, b16
certificates, J/B2/B3/Cell). On rc=99 (over cap) in a tree module K4D9S/T2/T3.T<k>: adds the module's shortest theorem
name to that tree's W_SMALL file, regenerates (gen61.py / gen61e.py + mkband61.py), logs to overcap.log, rebuilds the lists
and resumes. On rc=99 in a b16 .Ctx module: splitctx.py (hup -> Es/Up) and resume. Any other failure: STOP."""
import subprocess, os, re, sys, time
P = '/workspace/research/STRC6/k4d9/lean_probe'; W = '/workspace/research/STRC6/k4d9/w61d9'
OC = '/workspace/research/STRC6/k4d10/lean/notes/overcap.log'
def log(*a): print(time.strftime('%H:%M:%S'), *a, flush=True)
def sh(cmd, env=None): return subprocess.run(cmd, shell=True, cwd=W, env=env, capture_output=True, text=True)
def small(tree): f = os.path.join(W, 'W_SMALL_%s.txt' % tree); return open(f).read().strip() if os.path.exists(f) else ''
def regen(tree):
    env = dict(os.environ, W_SMALL=small(tree))
    if tree == 'S':
        r = sh('nice -n 19 python3 gen61.py', env); log(r.stdout.strip())
        top = open(os.path.join(W, 'S_TOP.txt')).read().split('.')[1].strip()
        g = os.path.join(P, 'src/K4D9S/Graph.lean'); s = open(g).read()
        s2 = re.sub(r'public import K4D9S\.T\d+\n', 'public import K4D9S.%s\n' % top, s)
        if s2 != s: open(g, 'w').write(s2)
    else:
        env.update(W_LIM='10', W_MODLIM='12')
        r = sh('nice -n 19 python3 gen61e.py %s' % tree[1], env); log(r.stdout.strip())
        r = sh('nice -n 19 python3 mkband61.py'); log(r.stdout.strip())
def lists():
    S = ['K4D9S.Defs', 'K4D9S.Var'] + open(W + '/S_MODULES.txt').read().split() + ['K4D9S.Cap', 'K4D9S.Graph']
    L = ['K4D9W61.Comp', 'K4D9W61.Bridge']
    for E in (2, 3): L += ['K4D9T%d.Defs' % E, 'K4D9T%d.Var' % E] + open(W + '/T%d_MODULES.txt' % E).read().split()
    L += open(W + '/b16_modules_0_69.txt').read().split() + open(W + '/W61_MODULES.txt').read().split()[2:]
    U = open(P + '/buildU6_list.txt').read().split()
    dd = lambda xs: list(dict.fromkeys(xs))
    return [('U6', dd(U)), ('S61', dd(S)), ('W61', dd(L))]
def build(m):
    r = subprocess.run(['./devk.sh', m], cwd=P, env=dict(os.environ, RESUME='1'), capture_output=True, text=True)
    out = r.stdout + r.stderr
    rc = None
    for ln in out.splitlines():
        mm = re.match(r'rc=(\d+) ', ln)
        if mm: rc = int(mm.group(1))
    if rc != 0: print(out[-4000:], flush=True)
    hw = [ln for ln in out.splitlines() if ln.startswith('VmHWM')]
    return rc, (hw[-1] if hw else '')
stage = 0
while True:
    L = lists()
    if stage >= len(L): break
    name, mods = L[stage]; restart = False
    for m in mods:
        rc, hw = build(m)
        log('rc=%s %s %s' % (rc, m, hw))
        if rc == 0: continue
        mt = re.match(r'(K4D9S|K4D9T2|K4D9T3)\.T\d+$', m)
        if rc == 99 and mt:
            tree = {'K4D9S': 'S', 'K4D9T2': 'T2', 'K4D9T3': 'T3'}[mt.group(1)]
            f = os.path.join(P, 'src', *m.split('.')) + '.lean'
            names = re.findall(r'^theorem (w6_[gf]*)', open(f).read(), re.M)
            pre = min(names, key=len)
            cur = [x for x in small(tree).split(',') if x]
            if pre in cur:
                log('STOP: %s still over cap with %s in W_SMALL' % (m, pre)); sys.exit(1)
            open(os.path.join(W, 'W_SMALL_%s.txt' % tree), 'w').write(','.join(cur + [pre]))
            open(OC, 'a').write('%s %s (6,1) tree %s rc=99 -> W_SMALL += %s (auto61)\n' % (time.strftime('%F %H:%M'), m, hw, pre))
            regen(tree); restart = True; break
        if rc == 99 and m.startswith('K4D9U6.V.') and 'theorem hup :' in open(os.path.join(P, 'src', *m.split('.')) + '.lean').read():
            r = subprocess.run(['python3', 'splitctx.py', m], cwd=P, capture_output=True, text=True)
            log('splitctx', r.returncode, r.stdout.strip()[:300])
            if r.returncode == 0:
                r2 = subprocess.run(['python3', 'uprows.py', m.rsplit('.', 1)[0] + '.Up'], cwd=P, capture_output=True, text=True)
                log('uprows', r2.returncode, r2.stdout.strip()[:300])
                if r2.returncode != 0: log('STOP: uprows failed'); sys.exit(1)
            if r.returncode == 0:
                open(OC, 'a').write('%s %s (6,1) b16 %s rc=99 -> split hup into Es/R0..R5/Up (auto61 splitctx.py + uprows.py)\n' % (time.strftime('%F %H:%M'), m, hw))
                restart = True; break
        log('STOP at %s rc %s' % (m, rc)); sys.exit(1)
    if restart: continue
    log('%s ALL OK' % name); stage += 1
log('CHAIN61 DONE')
