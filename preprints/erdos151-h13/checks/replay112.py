"""Build the isolated tranche 112 closure in a new private directory and audit it."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply112
import audit101
import focus112
import scope104
from endpoint103 import LEAN

FLAGS = ['-M49152', '--trust=0', '-j1', '-t0', '-DwarningAsError=true', '-DElab.async=false']
ROOTS = ['RamseyApply112', 'RamseyQuiet111', 'RamseyPriority112', 'RamseyBlank110',
         'RamseyCharge106', 'RamseyWindow112', 'RamseyBlank111', 'RamseyUnmarked112',
         'RamseyMarked112']
NAMED = [
    'PocketCover110.no_blank', 'PocketCover110.contact', 'Blank111.four', 'Blank111.price',
    'Charge106.payment', 'Few107.few', 'Radius108.seven', 'Quiet111.many', 'Quiet111.nonseven',
    'Quiet111.extend', 'Quiet111.priority', 'Quiet111.high_minimum', 'Quiet111.select',
    'Quiet111.impossible112', 'Blank110.Data.five', 'LinkedRows110.Data.nine',
    'Separation111.degree_sum', 'Contacts112.five', 'Contacts112.upper',
    'Restore112.marked', 'Restore112.labels', 'Restore112.balance', 'Restore112.capacity', 'Restore112.impossible',
    'Placed112.placed', 'Placed112.remove', 'Placed112.use_test',
    'MarkSums.local_of_placements', 'MarkSums.endpoint132_placements',
    'MarkSums.Bridge132_110.prices', 'MarkSums.endpoint132_112', 'MarkSums.endpoint131_112',
]


def prepare(scratch):
    scratch.mkdir(mode=0o700)
    for part in ['gen', 'olean', 'logs']:
        (scratch / part).mkdir()
    folder = scratch / 'gen'
    focus112.sources(folder)
    apply112.emit(folder)
    scope104.ROOTS = ROOTS
    sources = {}
    for name in scope104.closure(folder):
        src = folder / (name + '.lean')
        sources[name] = src if src.exists() else LEAN / src.name
    return sources


def setup(scratch, deps):
    base = LEAN.parents[1]
    for name in ['lean-toolchain', 'lake-manifest.json']:
        assert (deps / name).read_bytes() == (base / name).read_bytes(), name
    toolchain = (base / 'lean-toolchain').read_text().strip().replace('/', '--').replace(':', '---')
    binary = Path(os.environ.get('ELAN_HOME', Path.home() / '.elan')) / 'toolchains' / toolchain / 'bin/lean'
    path = [scratch / 'olean']
    for pkg in json.loads((base / 'lake-manifest.json').read_text())['packages']:
        directory = deps / '.lake/packages' / pkg['name']
        rev = subprocess.check_output(['git', '-C', directory, 'rev-parse', 'HEAD'], text=True).strip()
        assert rev == pkg['rev'], pkg['name']
        print(pkg['name'], rev)
        lib = directory / '.lake/build/lib/lean'
        if lib.is_dir():
            path.append(lib)
    os.environ['LEAN_PATH'] = os.pathsep.join(map(str, path))
    print(subprocess.check_output([binary, *FLAGS, '--version'], text=True).strip())
    return binary


def run(binary, args, log):
    start = time.monotonic()
    with log.open('xb') as out:
        proc = subprocess.Popen([binary, *FLAGS, *args], stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    elapsed = round(time.monotonic() - start, 3)
    if proc.returncode:
        sys.exit(f'Lean exited with {proc.returncode}, see {log}')
    return elapsed, usage.ru_maxrss, proc.returncode


def audit(scratch, binary, names):
    src = scratch / 'Audit112.lean'
    src.write_text(audit101.TEMPLATE.format(
        imports=''.join('import ' + audit101.MOD + n + '\n' for n in names),
        open='open Erdos151\n',
        named=''.join('#print axioms ' + n + '\n' for n in NAMED),
        names=',\n'.join('    ' + chr(96) + audit101.MOD + n for n in names)))
    log = scratch / 'logs/Audit112.log'
    stats = run(binary, [src], log)
    evidence = log.read_text()
    print(src.name, *stats, sha256(src.read_bytes()).hexdigest())
    print(evidence, end='')
    assert f'AUDITED {len(names)} modules ' in evidence and 'error' not in evidence


def main(scratch, deps):
    sources = prepare(scratch)
    binary = setup(scratch, deps)
    print('lean', *FLAGS, '-R ROOT -o OBJECT SOURCE')
    print(f'{len(sources)} sources with no sorry, sorryAx, admit or native_decide tokens')
    print('source / seconds / peak RSS KiB / exit / SHA-256')
    output = scratch / 'olean/MathProofs/Erdos151'
    output.mkdir(parents=True)
    for name, src in sources.items():
        root = LEAN.parents[1] if src.parent == LEAN else src.parent
        stats = run(binary, ['-R', root, '-o', output / (name + '.olean'), src],
                    scratch / 'logs' / (name + '.log'))
        print(src.name, *stats, sha256(src.read_bytes()).hexdigest(), flush=True)
    audit(scratch, binary, sources)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('usage: python3 -IB replay112.py /new/private/scratch /pinned/lean')
    folder = Path(sys.argv[1])
    if not folder.is_absolute() or folder.resolve().is_relative_to(LEAN.parents[2]):
        raise SystemExit('use a new private directory outside the checkout')
    main(folder.resolve(), Path(sys.argv[2]).resolve())
