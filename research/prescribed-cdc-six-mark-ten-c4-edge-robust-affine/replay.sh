#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Model.lean
"${LEAN:-lean}" Flip.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
for s in support audit check-support atlas atlas-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$s.cpp" -o "$tmp/$s"
done
cd "$tmp"
export PAIR_HALF=1 ALL_SCORES=1
unset SUPPORT SUPPORT_CERT
compare(){
 ./support "$1" 12 "$2" > "$3.log"
 ./audit "$1" 12 "$2" > "$3.audit"
 sed '$d' "$3.log" > A; sed '$d' "$3.audit" > B
 cmp A B
 grep -q "^passed $4 max " "$3.log"
 tail -1 "$3.log"
}
cover(){
 export SUPPORT=1 SUPPORT_CERT="$tmp/$3.cert"
 compare "$1" "$2" "$3" "$4"
 grep -q "geometry $5$" "$3.log"
 grep -q "geometry $5$" "$3.audit"
 unset SUPPORT SUPPORT_CERT
}
python3 "$here/geo.py"
compare P12.in 2 RESULT12 92/452
python3 "$here/more.py"
compare TRI12.in 3 TRIR12 2401/2907
compare CAP12.in 2 CAPR12 12804/17280
python3 "$here/extend.py"
cover QUAD12.in 4 QUAD12 483/486 139
cover TCAP12.in 3 TCAP12 24251/24288 2021
cover DCAP12.in 2 DCAP12 22186/22220 1865
cat ./*.cert | sort -u > support-certs
./check-support support-certs
python3 - <<'PY'
with open('block.in','w') as out:
 for s,n in [('QUAD12',4),('TCAP12',3),('DCAP12',2)]:
  for l in open(s+'.log'):
   if l.startswith('HARD '):print(n,*l.split()[1:-1],file=out)
assert sum(1 for _ in open('block.in'))==74
PY
./atlas < block.in > types.1
./atlas-audit < block.in > types.2
test "$(wc -l < types.1)" = 977
test "$(wc -l < types.2)" = 977
python3 "$here/verify.py" "$here/CERTIFICATE.json" types.1 types.2
