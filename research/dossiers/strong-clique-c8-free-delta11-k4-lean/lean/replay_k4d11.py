#!/usr/bin/env python3
"""replay_k4d11.py: clean, portable rebuild of package K4D11 (+ the K4D12 modules of #244, the K4D13 modules of #237 and the KGLow and KGen modules of #226 it imports, unchanged).
 1. compiles every `module` file under SRC/K4D11/** and the SRC/K4D12/**, SRC/K4D13/**, SRC/KGLow/**, SRC/KGen/** modules they import (transitively) into OUT/olean, one at a time in import (DAG) order, each with a Lean `--setup`
    JSON omitting .olean.private/.olean.server (gen_setup.py), flags -j1 -M 1400 -s 65536 -DElab.async=false;
 2. records max(polled VmHWM, fork-isolated child ru_maxrss) to OUT/vmhwm.tsv and enforces the cap for modules and audits;
 3. compiles AUDIT files (audit/AuditAxioms.lean, audit/AuditTypes.lean) against OUT/olean and saves their stdout (#print axioms) to OUT/<name>.out.
Args: --lean PATH, --mathlib-path "colon-separated olean dirs" (lake env printenv LEAN_PATH), --src DIR (contains K4D11/, K4D12/, K4D13/, KGLow/ and KGen/),
--out DIR (new/empty), --audit FILE... , optional --wrap "CMD" (prefix for lean, e.g. a memory-gated runner).
"""
import argparse, math, multiprocessing, os, re, resource, shlex, subprocess, sys, threading, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gen_setup import write_setup_json, parse_lean_imports

def is_module(p):
    for l in open(p, encoding='utf-8'):
        s = l.strip()
        if s and not s.startswith('--'): return s == 'module'
    return False

def peak_poll(tag, stop, res):
    """Sample Lean VmHWM; unavailable or missed /proc samples use OS rusage."""
    while not stop.is_set():
        try:
            pids = os.listdir('/proc')
        except OSError:
            return
        for pid in pids:
            if not pid.isdigit():
                continue
            try:
                with open(f'/proc/{pid}/cmdline', 'rb') as f:
                    cl = f.read().split(b'\0')
                if not cl or os.path.basename(cl[0]) != b'lean' or tag.encode() not in cl:
                    continue
                with open(f'/proc/{pid}/status') as f:
                    for line in f:
                        if line.startswith('VmHWM:'):
                            res[0] = max(res[0], int(line.split()[1]))
            except OSError:
                pass
        stop.wait(0.05)


def _measure_child(connection, cmd, env, tag):
    """A fresh fork has no previously waited-for children to inflate ru_maxrss.

    The wrapper, if any, must wait for its Lean child and propagate its status.
    Linux includes waited-for descendants in the wrapper's resource usage.
    """
    stop, sampled = threading.Event(), [0]
    poller = threading.Thread(target=peak_poll, args=(tag, stop, sampled))
    try:
        if resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss != 0:
            raise RuntimeError('child resource accounting is not isolated')
        poller.start()
        started = time.monotonic()
        result = subprocess.run(cmd, env=env, capture_output=True, text=True)
        elapsed = time.monotonic() - started
        usage = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        # ru_maxrss is bytes on Darwin, KiB on Linux and the other supported Unix hosts.
        usage_kib = usage / 1024 if sys.platform == 'darwin' else usage
        stop.set()
        poller.join()
        connection.send((result, sampled[0], usage_kib, elapsed))
    except Exception as exc:
        connection.send(RuntimeError(f'memory measurement failed: {exc}'))
    finally:
        stop.set()
        if poller.is_alive():
            poller.join()
        connection.close()


def run_measured(cmd, env, tag):
    """Return command output and per-invocation peaks, never cumulative rusage."""
    context = multiprocessing.get_context('fork')
    reader, writer = context.Pipe(duplex=False)
    worker = context.Process(target=_measure_child, args=(writer, cmd, env, tag))
    worker.start()
    writer.close()
    try:
        payload = reader.recv()
    except EOFError as exc:
        raise RuntimeError('memory measurement worker exited without a result') from exc
    finally:
        reader.close()
        worker.join()
    if worker.exitcode != 0:
        raise RuntimeError(f'memory measurement worker exited {worker.exitcode}')
    if isinstance(payload, Exception):
        raise payload
    return payload


def check_peak(name, peak_mib, cap_mib):
    """One fail-closed resource gate, shared by module and audit invocations."""
    if not math.isfinite(peak_mib) or peak_mib <= 0:
        raise ValueError(f'{name} peak memory not measured ({peak_mib} MiB)')
    if peak_mib > cap_mib:
        raise ValueError(f'{name} peak memory {peak_mib:.3f} MiB > {cap_mib} MiB')


def check_axioms(source, stdout):
    """Require all requested axiom reports and permit only the standard three."""
    expected = re.findall(r'^\s*#print\s+axioms\s+(\S+)\s*$', source, re.M)
    records = {}
    pattern = re.compile(
        r"^'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        re.M,
    )
    for match in pattern.finditer(stdout):
        name, axioms = match.groups()
        if name in records:
            raise ValueError(f'duplicate axiom report for {name}')
        values = {value.strip() for value in axioms.split(',')} if axioms else set()
        forbidden = values - {'propext', 'Classical.choice', 'Quot.sound'}
        if forbidden:
            raise ValueError(f'forbidden axioms for {name}: {sorted(forbidden)}')
        records[name] = values
    if re.search(r'\b(?:sorryAx|Lean\.ofReduceBool)\b', stdout):
        raise ValueError('forbidden axiom in audit stdout')
    remainder = pattern.sub('', stdout)
    if re.search(r'depends on axioms|does not depend on any axioms', remainder):
        raise ValueError('malformed axiom report')
    if len(expected) != len(set(expected)) or set(records) != set(expected):
        raise ValueError(f'axiom coverage mismatch: expected {len(expected)}, got {len(records)}; '
                         f'missing={sorted(set(expected) - set(records))}, '
                         f'unexpected={sorted(set(records) - set(expected))}')
    return len(records)


def main():
    ap = argparse.ArgumentParser()
    for x in ('--lean', '--mathlib-path', '--src', '--out'): ap.add_argument(x, required=True)
    ap.add_argument('--wrap', default=''); ap.add_argument('--audit', nargs='*', default=[])
    ap.add_argument('--max-vmhwm-mib', type=float, default=1000.0)  # per-module cap (Neon #265 MAJOR-2)
    a = ap.parse_args()
    if not math.isfinite(a.max_vmhwm_mib) or a.max_vmhwm_mib <= 0:
        ap.error('--max-vmhwm-mib must be finite and positive')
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
    if not roots:
        sys.exit('FAILED: no K4D11 source modules found')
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
            r, sampled, usage, elapsed = run_measured(cmd, env, tag)
            if r.returncode != 75:
                break
            log.write(f'rc=75 retry {attempt}\n'); log.flush(); time.sleep(30)
        peak = max(sampled, usage) / 1024
        log.write(f"rc={r.returncode} {elapsed:.1f}s peak={peak:.3f}MiB "
                  f"VmHWM={sampled}KiB ru_maxrss={usage}KiB {' '.join(cmd)[:300]}\n"
                  f"{r.stdout[-3000:]}{r.stderr[-3000:]}\n"); log.flush()
        if r.returncode != 0:
            sys.exit(f"FAILED rc={r.returncode}: {' '.join(cmd)[:300]}\n{r.stdout[-3000:]}{r.stderr[-3000:]}")
        return r, peak

    def record_peak(name, peak, artifact=None):
        tsv.write(f'{name}\t{peak:.6f}\n'); tsv.flush()
        try:
            check_peak(name, peak, a.max_vmhwm_mib)
        except ValueError as exc:
            if artifact and os.path.exists(artifact):
                os.remove(artifact)
            sys.exit(f'FAILED: {exc}' + (' (olean removed)' if artifact else ''))

    for k, m in enumerate(order, 1):
        sj = os.path.join(sroot, m.replace('.', '_') + '.setup.json')
        write_setup_json(mods[m], m, sj, olean_roots=[oroot] + mlp, src_roots=[src], is_module=True)
        o = os.path.join(oroot, m.replace('.', '/') + '.olean'); os.makedirs(os.path.dirname(o), exist_ok=True)
        r, pk = run(wrap + [a.lean, f'--setup={sj}', '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', '-R', src, '-o', o, mods[m]], mods[m])
        record_peak(m, pk, o)
        print(f'[{k}/{len(order)}] {m} ok peak={pk:.1f}MiB' + (' WARN:' + r.stdout.strip()[:200] if r.stdout.strip() else ''), flush=True)
    for f in a.audit:
        f = os.path.abspath(f); nm = os.path.basename(f)[:-5]
        sj = os.path.join(sroot, 'audit_' + nm + '.setup.json')
        write_setup_json(f, 'Audit' + nm, sj, olean_roots=[oroot] + mlp, src_roots=[src], is_module=is_module(f))
        r, pk = run(wrap + [a.lean, f'--setup={sj}', '-j1', '-M', '1400', '-s', '65536', '-DElab.async=false', f], f)
        with open(os.path.join(out, nm + '.out'), 'w') as audit_output:
            audit_output.write(r.stdout)
        record_peak('audit:' + nm, pk)
        try:
            with open(f, encoding='utf-8') as audit_source:
                check_axioms(audit_source.read(), r.stdout)
        except ValueError as exc:
            sys.exit(f'FAILED audit {nm}: {exc}')
        print(f'audit {nm} ok peak={pk:.1f}MiB', flush=True)
    print('REPLAY OK', flush=True)

if __name__ == '__main__': main()
