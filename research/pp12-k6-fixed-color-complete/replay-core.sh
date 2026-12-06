#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan alt; do "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"; done
python3 profiles.py > "$d/roster.txt" 2> "$d/CENSUS.log"
diff -u CENSUS.log "$d/CENSUS.log"
test "$(sha256sum "$d/roster.txt"|awk '{print $1}')" = "$(awk '{print $1}' ROSTER.sha256)"
python3 physical.py "$d/roster.txt" > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
python3 emit-masks.py > "$d/gauge-masks.txt"
diff -u gauge-masks.txt "$d/gauge-masks.txt"
awk '{print NR-1,$0}' "$d/roster.txt" > "$d/input"
"$d/scan" < "$d/input" > "$d/scan.log"
"$d/alt" < "$d/input" > "$d/alt.log"
python3 audit.py "$d/scan.log" "$d/alt.log" "$d/input" > "$d/AUDIT.log"
for k in scan alt AUDIT;do diff -u "$k.log" "$d/$k.log";done
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
