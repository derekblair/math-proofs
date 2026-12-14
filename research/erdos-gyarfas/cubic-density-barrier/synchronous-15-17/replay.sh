#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; src=$PWD
sha256sum -c MANIFEST.sha256
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
cp seed*.g6 commonN.py scan5.py extended.py verify_witness.py "$tmp/"
cd "$tmp"
for n in 15 16 17; do
 if [ -n "${GENG:-}" ]; then
   "$GENG" -q -f -d4 -D4 "$n" > "class$n.g6"
   diff -u <(LC_ALL=C sort "class$n.g6") <(LC_ALL=C sort "seed$n.g6")
 fi
 PYTHONDONTWRITEBYTECODE=1 python3 extended.py "$n" > "EXT$n.log"
 cmp "EXT$n.log" "$src/EXT$n.log"
 PYTHONDONTWRITEBYTECODE=1 python3 scan5.py "$n" > "SCAN5-$n.log"
 python3 - "$n" "SCAN5-$n.log" <<'PY'
import sys
n=int(sys.argv[1]); s=open(sys.argv[2]).read()
a,b={15:(676,0),16:(103573,3),17:(64548,6)}[n]
assert 'total factors '+str(a)+' genuine extensions '+str(b)+' fifth candidates Counter() genuine five 0' in s
PY
 echo "s=$n exact dual searches PASS"
done
for n in 16 17; do cmp "verified-four-$n.json" "$src/verified-four-$n.json"; done
python3 verify_witness.py | tee LITERALS.log
cmp LITERALS.log "$src/LITERALS.log"
