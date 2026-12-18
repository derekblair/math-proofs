#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
lean=${LEAN:-lean}
for f in Model DoubleRare OrdinaryBlock; do "$lean" "$f.lean"; done
python3 factor.py
python3 rank_symmetry.py
python3 rare_cuts.py
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
for tool in support audit check-support atlas atlas-audit maximal_atlas; do
  "${CXX:-c++}" -O3 -std=c++20 "$tool.cpp" -o "$temp/$tool"
done
cd "$temp"
export PAIR_HALF=1 ALL_SCORES=1
unset SUPPORT SUPPORT_CERT
compare(){
 ./support "$1" 7 "$2" > "$3.log"
 ./audit "$1" 7 "$2" > "$3.audit"
 sed '$d' "$3.log" > A
 sed '$d' "$3.audit" > B
 cmp A B
 grep -q "^passed $4 max .* geometry $5$" "$3.log"
 grep -q "^passed $4 max .* geometry $5$" "$3.audit"
 tail -1 "$3.log"
}
cover(){
 export SUPPORT=1 SUPPORT_CERT="$temp/$3.cert"
 compare "$@"
 unset SUPPORT SUPPORT_CERT
}
python3 "$here/geo.py"
compare P7.in 2 RESULT7 14/100 0
python3 "$here/more.py"
compare TRI7.in 3 TRIR7 215/341 0
compare CAP7.in 2 CAPR7 2155/4128 0
python3 "$here/extend.py"
cover QUAD7.in 4 QUAD7 99/110 35
cover TCAP7.in 3 TCAP7 5960/6048 899
cover DCAP7.in 2 DCAP7 12152/12290 2233
cat ./*.cert | sort -u > support-certs
./check-support support-certs | tee support-summary
grep -q '^independent exact support certificates 135 dimensions 4:12 5:66 6:57$' support-summary
PYTHONPATH="$here" python3 - <<'PY'
from factor import MISSING, combinations
from rank_symmetry import tag_maps
with open('block.in','w') as out:
 for s,n in [('QUAD7',4),('TCAP7',3),('DCAP7',2)]:
  for l in open(s+'.log'):
   if l.startswith('HARD '):print(n,*l.split()[1:-1],file=out)
assert sum(1 for _ in open('block.in')) == 237
E=[x for x in combinations(range(6),2) if x not in MISSING[1]]
with open('actions','w') as f:
 for p in tag_maps(E):print(*p,file=f)
PY
./atlas < block.in > types.1
./atlas-audit < block.in > types.2
test "$(wc -l < types.1)" = 218270
test "$(wc -l < types.2)" = 218270
./maximal_atlas actions canon.1 < types.1 > max.1
./maximal_atlas actions canon.2 < types.2 > max.2
cmp canon.1 canon.2
cmp canon.1.max canon.2.max
test "$(wc -l < canon.1)" = 9613
test "$(wc -l < canon.1.max)" = 9
python3 "$here/check_stencils.py" "$here/AFFINE.json" max.1 max.2
python3 "$here/emit_lean.py" "$here/AFFINE.json" > Lean.regenerated
cmp "$here/OrdinaryBlock.lean" Lean.regenerated
