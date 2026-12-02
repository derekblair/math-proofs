#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 - <<'PY'
from upgrade import lower_bound
lower_bound()
for k in range(56,64):
    lower=(10*k-(143-2*k)+9)//10
    chunks=(k-1)//15+1
    assert chunks<=5 and (lower+chunks-1)//chunks>10 and (lower+chunks-1)//chunks>=64-k
print('56–63 greedy 22-seat bounds all sufficient')
PY
python3 partial_profiles.py
python3 rots66.py
