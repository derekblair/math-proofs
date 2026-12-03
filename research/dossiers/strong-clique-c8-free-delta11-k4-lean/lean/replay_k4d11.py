#!/usr/bin/env python3
"""replay_k4d11.py: clean, portable rebuild of package K4D11 (+ the K4D12 modules of #244, the K4D13 modules of #237 and the KGLow and KGen modules of #226 it imports, unchanged).
 1. compiles every `module` file under SRC/K4D11/** and the SRC/K4D12/**, SRC/K4D13/**, SRC/KGLow/**, SRC/KGen/** modules they import (transitively) into OUT/olean, one at a time in import (DAG) order, each with a Lean `--setup`
    JSON omitting .olean.private/.olean.server (gen_setup.py), flags -j1 -M 1400 -s 65536 -DElab.async=false;
 2. records each lean process's peak VmHWM (polling /proc every 0.05 s) to OUT/vmhwm.tsv;
 3. compiles AUDIT files (audit/AuditAxioms.lean, audit/AuditTypes.lean) against OUT/olean and saves their stdout (#print axioms) to OUT/<name>.out.
Args: --lean PATH, --mathlib-path "colon-separated olean dirs" (lake env printenv LEAN_PATH), --src DIR (contains K4D11/, K4D12/, K4D13/, KGLow/ and KGen/),
--out DIR (new/empty), --audit FILE... , optional --wrap "CMD" (prefix for lean, e.g. a memory-gated runner).
"""
import argparse, os, shlex, subprocess, sys, threading, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_setup import write_setup_json, parse_lean_imports

def is_module(p):
    for l in open(p, encoding='utf-8'):
        s = l.strip()
        if s and not s.startswith('--'): return s == 'module'
    return False

def peak_poll(tag, stop, res):
    """max VmHWM (KiB) over lean processes whose cmdline contains tag"""
    while not stop.is_set():
        for pid in os.listdir('/proc'):
            if not pid.isdigit(): continue
            try:
                cl = open(f'/proc/{pid}/cmdline', 'rb').read().split(b'\0')
                if not cl or os.path.basename(cl[0]) != b'lean' or tag.encode() not in b' '.join(cl): continue
                for l in open(f'/proc/{pid}/status'):
                    if l.startswith('VmHWM:'): res[0] = max(res[0], int(l.split()[1]))
            except OSError: pass
        time.sleep(0.05)

def main():
    ap = argparse.ArgumentParser()
    for x in ('--lean', '--mathlib-path', '--src', '--out'): ap.add_argument(x, required=True)
    ap.add_argument('--wrap', default=''); ap.add_argument('--audit', nargs='*', default=[])
    ap.add_argument('--max-vmhwm-mib', type=float, default=1000.0)  # per-module cap (Neon #265 MAJOR-2)
    a = ap.parse_args()
    src, out = os.path.abspath(a.src), os.path.abspath(a.out)
    oroot, sroot = os.path.join(out, 'olean'), os.path.join(out, 'setup')
    for d in (oroot, sroot): os.makedirs(d, exist_ok=True)
    if os.listdir(oroot): sys.exit('OUT/olean not empty')
    mlp = [p for p in a.mathlib_path.split(':') if p]
    mods, roots = {}, []
    for pkg in ('K4D11', 'K4D12', 'K4D13', 'KGLow', 'KGen'):
        for r, _, fs in os.walk(os.path.join(src, pkg)):
            for fn in fs:
                if fn.endswith('.lean'):
                    p = os.path.join(r, fn); assert is_module(p), p
                    m = os.path.relpath(p, src)[:-5].replace('/', '.'); mods[m] = p
                    if pkg == 'K4D11': roots.append(m)
    order, st = [], {}
    def visit(m):
        if st.get(m) == 2: return
        if st.get(m) == 1: sys.exit('import cycle at ' + m)
        st[m] = 1
        for i in parse_lean_imports(mods[m]):
            if i in mods: visit(i)
        st[m] = 2; order.append(m)
    for m in sorted(roots): visit(m)
    wrap = shlex.split(a.wrap); env = dict(os.environ, LEAN_PATH=':'.join([oroot] + mlp))
    log = open(os.path.join(out, 'replay.log'), 'a'); tsv = open(os.path.join(out, 'vmhwm.tsv'), 'a')
    def run(cmd, tag):
        for attempt in range(400):   # rc 75 = memory-gate/lock wait: retry
            stop, res = threading.Event(), [0]
            th = threading.Thread(target=peak_poll, args=(tag, stop, res)); th.start()
            t = time.time(); r = subprocess.run(cmd, env=env, capture_output=True, text=True)
            stop.set(); th.join()
            if r.returncode != 75: break
            log.write(f'rc=75 retry {attempt}\n'); log.flush(); time.sleep(30)
        log.write(f"rc={r.returncode} {time.time()-t:.1f}s peak={res[0]/1024:.1f}MiB {' '.join(cmd)[:300]}\n{r.stdout[-3000:]}{r.stderr[-3000:]}\n"); log.flush()
        if r.returncode != 0: sys.exit(f"FAILED rc={r.returncode}: {' '.join(cmd)[:300]}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
        return r, res[0] / 1024
    for k, m in enumerate(order, 1):
        sj = os.path.join(sroot, m.replace('.', '_') + '.setup.json')
        write_setup_json(mods[m], m, sj, olean_roots=[oroot] + mlp, src_roots=[src], is_module=True)
        o = os.path.join(oroot, m.replace('.', '/') + '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True)
        r, pk = run(wrap + [a.lean, f'--setup={sj}', '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', '-R', src, '-o', o, mods[m]], mods[m])
        tsv.write(f'{m}\t{pk:.1f}\n'); tsv.flush()
        if pk <= 0: sys.exit(f'FAILED: VmHWM of {m} not measured (0 MiB)')
        if pk > a.max_vmhwm_mib: os.remove(o); sys.exit(f'FAILED: {m} VmHWM {pk:.1f} MiB > {a.max_vmhwm_mib} MiB (olean removed)')
        print(f'[{k}/{len(order)}] {m} ok peak={pk:.1f}MiB' + (' WARN:' + r.stdout.strip()[:200] if r.stdout.strip() else ''), flush=True)
    for f in a.audit:
        f = os.path.abspath(f); nm = os.path.basename(f)[:-5]
        sj = os.path.join(sroot, 'audit_' + nm + '.setup.json')
        write_setup_json(f, 'Audit' + nm, sj, olean_roots=[oroot] + mlp, src_roots=[src], is_module=is_module(f))
        r, pk = run(wrap + [a.lean, f'--setup={sj}', '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', f], f)
        open(os.path.join(out, nm + '.out'), 'w').write(r.stdout); tsv.write(f'audit:{nm}\t{pk:.1f}\n'); tsv.flush()
        print(f'audit {nm} ok peak={pk:.1f}MiB', flush=True)
    print('REPLAY OK', flush=True)

if __name__ == '__main__': main()
