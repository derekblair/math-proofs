#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
PYTHONDONTWRITEBYTECODE=1 python3 -u - <<'PY'
from fast_iso import external_check, sparse_classes
from fixed_paths import solve
external_check(8)
assert len(sparse_classes(8))==340
assert len(sparse_classes(9))==1121
for n in (27,28):
    counts,hard=solve(n,18,(7,12,14,16))
    assert not counts and not hard
PY
