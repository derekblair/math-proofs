#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp *.py *.cpp "$t"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1
python verify_palette.py
python regions.py
g++ -O3 -std=c++17 fast.cpp -o wheel
CENTER=4 python encode_all.py | ./wheel >p4.log
CENTER=5 python encode_p5_orbit.py | ./wheel >p5.log
test "$(tail -1 p4.log)" = '148777 70655974 0'
test "$(tail -1 p5.log)" = '487188 24773235 0'
! grep -q BAD p4.log
! grep -q BAD p5.log
cat p4.log p5.log
python double_all.py >double.log
python - <<'PY'
import ast
rows={ast.literal_eval(k):v for k,v in ast.literal_eval(open('double.log').readlines()[-1])}
E={k:v for k,v in rows.items() if k[0]=='extension'}
assert sum(v for k,v in E.items() if k[-1]=='tested')==160008
assert not any(k[-1]=='survive' and v for k,v in E.items())
print('Both H3 and B2 double-edge extensions: 160008 masks, zero survive')
PY
g++ -O3 -std=c++17 -DWEIGHTED fast.cpp -o wheel-weighted
CENTER=5 WEIGHTED=1 MAX_CHORDS=1 python encode_all.py | ./wheel-weighted >raw.weight
CENTER=5 WEIGHTED=1 MAX_CHORDS=1 python encode_p5_orbit.py | ./wheel-weighted >orbit.weight
cmp raw.weight orbit.weight
test "$(tail -1 raw.weight)" = '109184 27381464 0'
echo 'P5 raw-vs-weighted-orbit agreement, at most one chord: 109184 27381464 0'
