#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
research=$(CDPATH='' cd -- "${1:-$here/..}" && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
cd "$here"; sha256sum -c SOURCE.sha256
node "$research/tomar-triangle-zero-orbits/verify.js" --emit-representatives > "$t/MASTER.log"
sed -n '573p' "$t/MASTER.log" | cmp - SEED.jsonl
python3 census.py "$t/MASTER.log" | cmp - CENSUS.log
"${CXX:-c++}" -std=c++20 -O2 census.cpp -o "$t/census"
python3 - "$t/MASTER.log" <<'PY' | "$t/census" |cmp - CENSUS.log
import json,sys
with open(sys.argv[1]) as f:
 for l in f:print(*json.loads(l)['rectangleCodes'])
PY
export TOMAR_SOLVER="${TOMAR_SOLVER:-$research/tomar-triangle-coupled-partial-spreads/solver.js}"
printf '%s  %s\n' 55925abfec5338ad95bcac10ab00948048d6f91e02699d68c49d75d832986071 "$TOMAR_SOLVER" | sha256sum -c -
node fibre.js SEED.jsonl 3000000 | cmp - RESULT.log
python3 audit.py SEED.jsonl RESULT.log | cmp - AUDIT.log
echo 'two-maximum normalized fibre replay passed'
