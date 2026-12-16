#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$source_dir"
sha256sum -c SHA256SUMS
cp verify_polar.py enumerate_columns.cpp choose_columns.py verify_rup.py trim_rup.py PolarLRAT.lean "$tmp/"
cd "$tmp"
export PYTHONOPTIMIZE=0
python3 - <<'PY'
import runpy
x=runpy.run_path('verify_polar.py')
with open('graph.txt','w') as f:
 for row in x['shores']: print(*row,file=f)
 for row in x['N']: print(*(int(j in row) for j in range(117)),file=f)
PY
"${CXX:-g++}" -O3 -std=c++20 enumerate_columns.cpp -o enumerate_columns
./enumerate_columns <graph.txt >columns.txt
test "$(grep -c '^COVER .* 135$' columns.txt)" = 13
grep -F 'nonempty 13 large 13 covers 13 histogram 0:702 135:13' columns.txt
python3 choose_columns.py
rc=0
"${CADICAL:-cadical}" --lrat --no-binary --seed=31 choose.cnf choose.lrat >solver.log || rc=$?
test "$rc" = 20
grep -Fx 's UNSATISFIABLE' solver.log
python3 verify_rup.py choose.cnf choose.lrat
python3 trim_rup.py
python3 verify_rup.py small.cnf small.lrat
"${LEAN:-lean}" "$tmp/PolarLRAT.lean"
