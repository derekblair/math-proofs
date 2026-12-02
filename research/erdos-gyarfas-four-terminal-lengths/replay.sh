#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 - <<'PY'
from scout3 import generate
from pathlib import Path
profiles=list(generate())
expected=[tuple(map(int,line.split())) for line in Path('EXPECTED_PROFILES.txt').read_text().splitlines()]
assert profiles==expected
assert len(profiles)==82
assert [sum((a==1,a==2,a>=3)[i] for a,b,c in profiles) for i in range(3)]==[12,3,67]
print('Exact profile domain regenerated')
PY
python3 cover3.py |tee "${REPLAY_OUT:-COVER.replay}"
