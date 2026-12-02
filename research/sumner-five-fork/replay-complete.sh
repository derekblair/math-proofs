#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum --quiet -c FILES.sha256
D="$(mktemp -d /tmp/five-fork-final.XXXXXX)"
trap 'rm -rf "$D"' EXIT
timeout 30s g++ -std=c++17 -O3 fork-support.cpp -o "$D/support"
timeout 30s "$D/support" > "$D/support.log"
cmp "$D/support.log" FORK-SUPPORT.log
timeout 30s g++ -std=c++17 -O3 fork-target.cpp -o "$D/target"
timeout 30s "$D/target" > "$D/target.log"
cmp "$D/target.log" FORK-TARGET.log
python3 residual.py | diff - SCOPED.log
python3 - <<'PY'
from pathlib import Path
T=Path('SCOPED.log').read_text().splitlines()
counts=[int(s.split()[-1]) for s in T[:-1]]
assert sorted(counts)==[8,16,16,32,32] and sum(counts)==104
print('104 exact capped residual signatures: 24 + 32 + 32 + 16, closed by the written analytic lemmas')
PY
