#!/usr/bin/env python3
"""replay_d6.py: clean, portable rebuild of the Delta=6 package (STRC6/d6sat dossier).
 1. compiles every `module` file under SRC (D6/**) into OUT/olean, one at a time in import (DAG) order, each with a Lean
    `--setup` JSON that omits .olean.private/.olean.server (gen_setup.py), flags -j1 -M 1400 -s 65536 -DElab.async=false;
 2. runs the 36 plain emitters EmitC6_D6_s*.lean with D6_EMIT_DIR=OUT/cnf and checks every CNF's sha256 against
    LRAT_MANIFEST.tsv (column cnf_sha256);
 3. optionally (--lrat-xz-dir + --cake) re-checks every leaf: xz -dc <leaf>.lrat.xz | cake_lpr <cnf> <lrat>, requiring the line
    "s VERIFIED UNSAT" (cake_lpr exits 0 on rejection too, so the exit code is NOT the criterion);
 4. prints `#print axioms` output of SoundnessC6_D6_Mathlib (the headline module) to OUT/axioms.out.
Env/args: --lean PATH, --mathlib-path "colon-separated Mathlib/Lean olean dirs" (lake env printenv LEAN_PATH),
--src DIR (contains D6/), --out DIR (must be empty/new), --manifest LRAT_MANIFEST.tsv, optional --wrap "CMD" (prefix for lean, e.g.
a memory-gated runner), --cake-wrap "CMD" (prefix for cake_lpr).
"""
import argparse, hashlib, json, os, re, shlex, subprocess, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_setup import write_setup_json, parse_lean_imports

def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()

def is_module(p):
    for l in open(p, encoding='utf-8'):
        s = l.strip()
        if s and not s.startswith('--'): return s == 'module'
    return False

def main():
    ap = argparse.ArgumentParser()
    for a in ('--lean', '--mathlib-path', '--src', '--out', '--manifest'): ap.add_argument(a, required=True)
    ap.add_argument('--wrap', default=''); ap.add_argument('--cake-wrap', default='')
    ap.add_argument('--lrat-xz-dir'); ap.add_argument('--cake')
    a = ap.parse_args()
    src, out = os.path.abspath(a.src), os.path.abspath(a.out)
    oroot, sroot, croot = (os.path.join(out, x) for x in ('olean', 'setup', 'cnf'))
    for d in (oroot, sroot, croot): os.makedirs(d, exist_ok=True)
    if os.listdir(oroot): sys.exit('OUT/olean not empty')
    mlp = [p for p in a.mathlib_path.split(':') if p]
    files = {}
    for r, _, fs in os.walk(os.path.join(src, 'D6')):
        for fn in fs:
            if fn.endswith('.lean'):
                p = os.path.join(r, fn); files[os.path.relpath(p, src)[:-5].replace('/', '.')] = p
    mods = {m: p for m, p in files.items() if is_module(p)}
    emit = sorted(m for m in files if m not in mods)
    order, state = [], {}
    def visit(m):
        if state.get(m) == 2: return
        if state.get(m) == 1: sys.exit('import cycle at ' + m)
        state[m] = 1
        for i in parse_lean_imports(mods[m]):
            if i in mods: visit(i)
        state[m] = 2; order.append(m)
    for m in sorted(mods): visit(m)
    wrap = shlex.split(a.wrap); env = dict(os.environ, LEAN_PATH=':'.join([oroot] + mlp))
    log = open(os.path.join(out, 'replay.log'), 'a')
    def run(cmd, extra_env=None, need_ok=True):
        for attempt in range(200):   # rc 75 = memory-gate/lock wait from a wrapper: retry
            t = time.time(); r = subprocess.run(cmd, env=dict(env, **(extra_env or {})), capture_output=True, text=True)
            if r.returncode != 75: break
            log.write(f"rc=75 retry {attempt}\n"); log.flush(); time.sleep(30)
        log.write(f"rc={r.returncode} {time.time()-t:.1f}s {' '.join(cmd)[:300]}\n{r.stdout[-2000:]}{r.stderr[-2000:]}\n"); log.flush()
        if need_ok and r.returncode != 0: sys.exit(f"FAILED rc={r.returncode}: {' '.join(cmd)[:300]}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
        return r
    for k, m in enumerate(order, 1):
        sj = os.path.join(sroot, m.replace('.', '_') + '.setup.json')
        write_setup_json(mods[m], m, sj, olean_roots=[oroot] + mlp, src_roots=[src], is_module=True)
        o = os.path.join(oroot, m.replace('.', '/') + '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True)
        r = run(wrap + [a.lean, f'--setup={sj}', '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', '-R', src, '-o', o, mods[m]])
        if m == 'D6.SoundnessC6_D6_Mathlib':
            open(os.path.join(out, 'axioms.out'), 'w').write(r.stdout)
        print(f'[{k}/{len(order)}] {m} ok', flush=True)
    for m in emit:
        run(wrap + [a.lean, '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', files[m]], {'D6_EMIT_DIR': croot})
    print(f'emitters {len(emit)} ok', flush=True)
    rows = [l.rstrip('\n').split('\t') for l in open(a.manifest)]
    hdr, rows = rows[0], rows[1:]; li, ci = hdr.index('leaf_id'), hdr.index('cnf_sha256')
    bad = [r[li] for r in rows if not os.path.exists(os.path.join(croot, r[li] + '.cnf')) or sha(os.path.join(croot, r[li] + '.cnf')) != r[ci]]
    extra = set(f[:-4] for f in os.listdir(croot)) - set(r[li] for r in rows)
    print(f'CNF byte-identity: {len(rows)-len(bad)}/{len(rows)} match, extra={len(extra)}', flush=True)
    if bad or extra: sys.exit(f'CNF mismatch: {bad[:5]} extra {list(extra)[:5]}')
    if a.lrat_xz_dir and a.cake:
        cw = shlex.split(a.cake_wrap); ok = 0; tmp = os.path.join(out, 'cur.lrat')
        for r in rows:
            with open(tmp, 'wb') as f: subprocess.run(['xz', '-dc', os.path.join(a.lrat_xz_dir, r[li] + '.lrat.xz')], stdout=f, check=True)
            res = run(cw + [a.cake, os.path.join(croot, r[li] + '.cnf'), tmp], need_ok=False)
            if res.returncode == 0 and res.stdout.strip().splitlines()[-1:] == ['s VERIFIED UNSAT']: ok += 1
            else: sys.exit(f'LRAT check FAILED for {r[li]} rc={res.returncode}: {res.stdout[-500:]}')
            os.remove(tmp)
        print(f'cake_lpr: {ok}/{len(rows)} s VERIFIED UNSAT', flush=True)
    print('REPLAY OK', flush=True)

if __name__ == '__main__': main()
