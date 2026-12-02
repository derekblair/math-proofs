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
g++ -O3 -std=c++17 fast.cpp -o wheel5
run() {
  tag="$1"; expect="$2"; shift 2
  "$@" >"$tag.log"
  ! grep -q BAD "$tag.log"
  test "$(tail -1 "$tag.log")" = "$expect"
  printf '%s %s\n' "$tag" "$expect"
}
run P4 '148777 70655974 0' bash -o pipefail -c 'CENTER=4 python encode_all.py | ./wheel5'
run P5 '989675 93750299 0' bash -o pipefail -c 'CENTER=5 python encode.py | ./wheel5'
python double_all.py >double.log
python - <<'PY'
import ast
rows={ast.literal_eval(k):v for k,v in ast.literal_eval(open('double.log').readlines()[-1])}
E={k:v for k,v in rows.items() if k[0]=='extension'}
assert sum(v for k,v in E.items() if k[-1]=='tested')==160008
assert not any(k[-1]=='survive' and v for k,v in E.items())
print('Both H3 and B2 double-edge extensions: 160008 masks, zero survive')
PY
python alt_three.py >alt3.log
python wheel6_regions.py
python alt_combine.py
g++ -O3 -std=c++17 h3_fast.cpp -o wheel6
run H3 '21281 120418 0' bash -o pipefail -c 'python h3_wheel.py | ./wheel6'
python b2_regions.py > b2-shapes.log
test "$(tail -1 b2-shapes.log)" = 'total 48'
echo 'B2 high-pairs capped incidence orders: 48'
g++ -O3 -std=c++17 b2_fast.cpp -o b2
run B2 '1174578 1138885472 0' bash -o pipefail -c 'python b2_encode.py | ./b2'
python low_n0_2b_o.py
