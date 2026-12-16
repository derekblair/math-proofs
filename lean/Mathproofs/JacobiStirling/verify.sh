#!/usr/bin/env bash
# Verify every source file in this family without fetching or changing packages.
set -euo pipefail
SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
exec python3 - "$SCRIPT_DIR" <<'PY'
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import shlex
import subprocess
import sys
import time

family_dir = Path(sys.argv[1]).resolve()
lean_root = family_dir.parents[1]
log_path = family_dir / 'verification.log'
started = time.perf_counter()
files = [
    'Mathproofs/JacobiStirling/Basic.lean',
    'Mathproofs/JacobiStirling/Laguerre.lean',
    'Mathproofs/JacobiStirling/Evaluation.lean',
    'Mathproofs/JacobiStirling/Sharpness.lean',
    'Mathproofs/JacobiStirling.lean',
]

with log_path.open('w') as log:
    def record(message):
        print(message, flush=True)
        log.write(message + '\n')
        log.flush()

    def run(argv):
        record('$ ' + shlex.join(argv))
        before = time.perf_counter()
        result = subprocess.run(argv, cwd=lean_root, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.stdout:
            record(result.stdout.rstrip('\n'))
        record(f'exit_status={result.returncode}; wall_seconds={time.perf_counter()-before:.6f}')
        if result.returncode:
            raise RuntimeError(f'command failed: {shlex.join(argv)}')
        return result.stdout.strip()

    try:
        record('JacobiStirling verification — actual command outputs')
        record('UTC: ' + datetime.now(timezone.utc).isoformat())
        record('Working directory: ' + str(lean_root))
        toolchain = (lean_root / 'lean-toolchain').read_text().strip()
        record('Toolchain pin: ' + toolchain)
        manifest = json.loads((lean_root / 'lake-manifest.json').read_text())
        packages_dir = (lean_root / manifest.get('packagesDir', '.lake/packages')).resolve()
        record('Existing packages: ' + str(packages_dir))
        overrides = []
        for package in manifest['packages']:
            if package['type'] != 'git':
                raise RuntimeError('Expected pinned git package: ' + package['name'])
            checkout = packages_dir / package['name']
            if not checkout.is_dir():
                raise RuntimeError('Missing existing package checkout: ' + str(checkout))
            head = run(['git', '-C', str(checkout), 'rev-parse', 'HEAD'])
            if head != package['rev']:
                raise RuntimeError('Package pin mismatch: ' + package['name'])
            record('PIN MATCH: ' + package['name'] + ' ' + head)
            source_dir = checkout / package.get('subDir') if package.get('subDir') else checkout
            overrides.append(dict(type='path', name=package['name'],
                scope=package.get('scope', ''), dir=str(source_dir),
                configFile=package['configFile'], manifestFile=package['manifestFile'],
                inherited=package.get('inherited', False)))
        override_path = lean_root / '.lake/cache-packages.json'
        run(['git', 'check-ignore', '.lake/cache-packages.json'])
        override_path.write_text(json.dumps(dict(version=manifest['version'],
                                                packages=overrides), indent=2)+'\n')
        record('Wrote ignored local path overrides; dependency files unchanged.')
        for name in files + ['Mathproofs.lean', 'lean-toolchain', 'lake-manifest.json']:
            data = (lean_root / name).read_bytes()
            record('sha256 ' + sha256(data).hexdigest() + '  ' + name)
        top_imports = (lean_root / 'Mathproofs.lean').read_text().splitlines()
        if 'import Mathproofs.JacobiStirling' not in top_imports:
            raise RuntimeError('Family import missing from Mathproofs.lean')
        record('Integration: Mathproofs.lean imports Mathproofs.JacobiStirling.')
        lake = ['lake', '--packages=.lake/cache-packages.json']
        version = run(lake + ['env', 'lean', '--version'])
        expected_version = toolchain.rsplit(':v', 1)[-1]
        if f'version {expected_version}' not in version:
            raise RuntimeError('Lean version differs from lean-toolchain')
        run(lake + ['build', 'Mathproofs.JacobiStirling'])
        for name in files:
            run(lake + ['env', 'lean', name])
        record(f'PASS: all five family files; total_wall_seconds={time.perf_counter()-started:.6f}')
    except Exception as error:
        record('FAIL: ' + str(error))
        record(f'total_wall_seconds={time.perf_counter()-started:.6f}')
        raise SystemExit(1)
PY
