#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sha256sum -c SOURCE.sha256
${CXX:-c++} -std=c++17 -O3 -Wall -Wextra order22.cpp -o "$tmp/order22"
"$tmp/order22" 22 | tee "$tmp/actual"
diff -u EXPECTED22.txt "$tmp/actual"
python3 - <<'PY'
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path('../erdos-gyarfas-disconnected-exterior').resolve()))
from fixed_paths import solve
for n,L in [(26,18),(27,21),(28,21)]:
    counts,hard=solve(n,L,(7,12,14,16) if L==18 else (4,6,15))
    assert not counts and not hard, (n,L,counts,hard)
PY
