#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan alt;do "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c";done
python3 count.py 0 16 66 77 124 181 206 > "$d/roster" 2> "$d/CENSUS.log"
diff -u CENSUS.log "$d/CENSUS.log"
diff -u roster.txt "$d/roster"
python3 physical.py "$d/roster" > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
awk '{print NR-1,$0}' "$d/roster" > "$d/input"
"$d/scan" < "$d/input" > "$d/scan.log"
"$d/alt" < "$d/input" > "$d/alt.log"
python3 audit.py "$d/scan.log" "$d/alt.log" "$d/input" > "$d/AUDIT.log"
for c in scan alt AUDIT;do diff -u "$c.log" "$d/$c.log";done
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
