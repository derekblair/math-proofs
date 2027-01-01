#!/usr/bin/env python3
"""Fresh Lean build of listed Erdos151 modules into a private object tree.

Every invocation of lean uses the pinned 4.35.0 executable with
  --trust=0 -j1 -t0 -M 24576 -DwarningAsError=true -DElab.async=false
No lower memory cap is used. The lane cgroup may stop a run; that is
reported as a failure, never worked around.

Sources are read from the checkout or from a generated tree made by
stream100.py --write. Objects and one JSON record per module go to the
scratch directory, which must lie outside the checkout. LEAN_PATH must
contain the manifest-pinned Mathlib objects of the dependencies and the
scratch object tree. Nothing here installs, fetches or writes packages.

  LEAN_PATH=... python3 -IB build101.py --scratch "$S" [--gen "$S/gen"] \
      --checkout "$checkout/lean" --workers 2 --list modules.txt
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MOD = 'MathProofs.Erdos151.'
ARGS = ['--trust=0', '-j1', '-t0', '-M', '24576', '-DwarningAsError=true', '-DElab.async=false']
IMP = re.compile(r'^import\s+(\S+)', re.M)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--scratch', type=Path, required=True)
    ap.add_argument('--gen', type=Path, help='generated module tree')
    ap.add_argument('--checkout', type=Path, required=True, help='the lean directory of the checkout')
    ap.add_argument('--lean', default='lean', help='pinned lean 4.35.0 executable')
    ap.add_argument('--workers', type=int, default=2)
    ap.add_argument('--list', type=Path, action='append', default=[])
    ap.add_argument('--force', action='store_true')
    ap.add_argument('modules', nargs='*')
    a = ap.parse_args()
    if not os.environ.get('LEAN_PATH'):
        ap.error('LEAN_PATH is not set')
    S = a.scratch.resolve()
    root = a.checkout.resolve()
    if S.is_relative_to(root):
        ap.error('scratch must lie outside the checkout')
    names = list(a.modules)
    for f in a.list:
        names += [l.strip() for l in f.read_text().splitlines() if l.strip() and not l.startswith('#')]
    names = list(dict.fromkeys(n.removeprefix(MOD) for n in names))
    if not names:
        ap.error('no modules')
    for d in ('olean/MathProofs/Erdos151', 'logs/json'):
        (S / d).mkdir(parents=True, exist_ok=True)

    def src_of(name):
        rel = Path(*name.split('.')).with_suffix('.lean')
        g = a.gen / rel if a.gen else None
        if g is not None and g.exists():
            return g
        c = root / 'MathProofs' / 'Erdos151' / rel
        if c.exists():
            return c
        raise FileNotFoundError(name)

    def deps_of(src):
        return [m.removeprefix(MOD) for m in IMP.findall(src.read_text()) if m.startswith(MOD)]

    def build_one(name):
        src = src_of(name)
        olean = S / 'olean' / 'MathProofs' / 'Erdos151' / Path(*name.split('.')).with_suffix('.olean')
        rec = S / 'logs' / 'json' / (name + '.json')
        digest = hashlib.sha256(src.read_bytes()).hexdigest()
        if olean.exists() and rec.exists() and not a.force:
            try:
                old = json.loads(rec.read_text())
                if old.get('sha256') == digest and old.get('exit') == 0 and old.get('args') == ARGS:
                    return dict(old, cached=True)
            except json.JSONDecodeError:
                pass
        log = S / 'logs' / (name + '.log')
        cmd = ['/usr/bin/time', '-f', '%e %M %x', '-o', str(S / 'logs' / 'json' / (name + '.time')),
               a.lean, *ARGS, '-R', str(root), '-o', str(olean), str(src)]
        if a.gen is not None and src.is_relative_to(a.gen.resolve()):
            cmd[cmd.index('-R') + 1] = str(a.gen.resolve())
        t0 = time.time()
        with log.open('wb') as f:
            proc = subprocess.run(cmd, cwd=str(root), stdout=f, stderr=subprocess.STDOUT)
        elapsed = time.time() - t0
        try:
            te, rss, status = (S / 'logs' / 'json' / (name + '.time')).read_text().split()
            te, rss, status = float(te), int(rss), int(status)
        except ValueError:
            te = rss = status = -1
        r = dict(module=name, source=str(src), sha256=digest, args=ARGS, exit=proc.returncode,
                 time_status=status, utc=time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(t0)),
                 seconds=round(elapsed, 3), lean_seconds=te, peak_rss_kib=rss)
        rec.write_text(json.dumps(r) + '\n')
        if proc.returncode != 0:
            olean.unlink(missing_ok=True)
        return r

    nameset = set(names)
    need, dependents = {}, {n: [] for n in names}
    for n in names:
        d = set(deps_of(src_of(n)))
        for x in d - nameset:
            if not (S / 'olean' / 'MathProofs' / 'Erdos151' / Path(*x.split('.')).with_suffix('.olean')).exists():
                raise FileNotFoundError(f'{n} needs unbuilt dependency {x}')
        need[n] = d & nameset
        for x in need[n]:
            dependents[x].append(n)
    ready = [n for n in names if not need[n]]
    done, pending, failed, blocked = {}, {}, [], set()

    def release(n):
        for m in dependents[n]:
            need[m].discard(n)
            if not need[m] and m not in done and m not in blocked and m not in failed:
                ready.append(m)

    with ThreadPoolExecutor(max_workers=a.workers) as pool:
        while ready or pending:
            while ready and len(pending) < a.workers:
                pending[pool.submit(build_one, ready.pop(0))] = None
            finished = [f for f in list(pending) if f.done()]
            if not finished:
                time.sleep(0.2)
                continue
            for f in finished:
                del pending[f]
                r = f.result()
                n = r['module']
                done[n] = r
                tag = 'CACHED' if r.get('cached') else ('OK' if r['exit'] == 0 else 'FAIL')
                print(f"{tag} {n} {r['seconds']}s rss={r.get('peak_rss_kib')} exit={r['exit']}", flush=True)
                if r['exit'] == 0:
                    release(n)
                else:
                    failed.append(n)
                    stack = [n]
                    while stack:
                        for m in dependents[stack.pop()]:
                            if m not in blocked and m not in done:
                                blocked.add(m)
                                stack.append(m)
    rest = [n for n in names if n not in done]
    print(f'SUMMARY modules={len(done)} ok={sum(1 for r in done.values() if r["exit"] == 0)} '
          f'failed={len(failed)} blocked={len(blocked)} unbuilt={len(rest)}', flush=True)
    if failed:
        print('FAILED', ' '.join(failed), flush=True)
    if rest:
        print('UNBUILT', ' '.join(rest), flush=True)
    return 1 if failed or rest else 0


if __name__ == '__main__':
    sys.exit(main())
