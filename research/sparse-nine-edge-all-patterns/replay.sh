#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
python3 role-control.py > "$w"
cmp "$w" ROLE-REPLAY.log
cat "$w"
python3 - <<'PY'
from pathlib import Path
p=Path('../sparse-nine-edge-two-obstructions/OVERLAP.log')
ls=p.read_text().splitlines()
assert sum(x.startswith('P11-ALREADY-COVERED ') for x in ls)==13
assert {x.split()[1] for x in ls if x.startswith('REMAINING ')}=={'prism','K3,3'}
assert 'TOTAL 73' in Path('../sparse-eight-edge-pattern-count/CENSUS.log').read_text().splitlines()
print('ALL-NINE-EDGE-BLOCK-COVERAGE-PASS')
PY
