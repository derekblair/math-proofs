#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in census independent scan alt; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 model.py > "$d/PACKS.log"
diff -u PACKS.log "$d/PACKS.log"
python3 literal.py > "$d/PACK-REPS.txt"
diff -u PACK-REPS.txt "$d/PACK-REPS.txt"
python3 geometry.py "$d/PACK-REPS.txt" > "$d/GEOMETRY.log"
diff -u GEOMETRY.log "$d/GEOMETRY.log"
python3 catalog.py > "$d/catalog"
"$d/census" < "$d/catalog" > "$d/free.ids" 2> "$d/CENSUS.log"
diff -u CENSUS.log "$d/CENSUS.log"
python3 catalog.py "$d/free.ids" > "$d/free.txt"
test "$(sha256sum "$d/free.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 independent.py "$d/PACK-REPS.txt" "$d/free.txt" > "$d/phys"
"$d/independent" < "$d/phys" > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
python3 select.py "$d/free.txt" 0 978 > "$d/pack0.txt"
python3 select.py "$d/free.txt" pilot > "$d/pilot.txt"
awk '{print $1}' "$d/pilot.txt" > "$d/pilot.idx"
awk '{print $1}' BASELINE-PILOT.log | cmp - "$d/pilot.idx"
test "$(awk '{for(i=3;i<=6;i++) n+=$i>=0}END{print n}' BASELINE-PILOT.log)" = 1149
for c in pack0 pilot; do
 k=$(echo "$c"|tr '[:lower:]' '[:upper:]')
 "$d/scan" < "$d/$c.txt" > "$d/$k-SCAN.log"
 "$d/alt" < "$d/$c.txt" > "$d/$k-ALT.log"
 python3 audit.py "$d/$k-SCAN.log" "$d/$k-ALT.log" "$d/$c.txt" > "$d/$k-AUDIT.log"
 for p in SCAN ALT AUDIT; do diff -u "$k-$p.log" "$d/$k-$p.log";done
done
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
