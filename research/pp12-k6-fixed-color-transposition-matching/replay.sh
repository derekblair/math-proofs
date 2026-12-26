#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan alt; do "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"; done
python3 profiles.py > "$d/roster.txt" 2> "$d/CENSUS.log"
diff -u roster.txt "$d/roster.txt"
diff -u CENSUS.log "$d/CENSUS.log"
python3 physical.py "$d/roster.txt" > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
python3 emit-masks.py > "$d/masks.txt"
diff -u masks.txt "$d/masks.txt"
awk '{$1=NR-1;print}' "$d/roster.txt" > "$d/input"
"$d/scan" < "$d/input" > "$d/scan.log"
"$d/alt" < "$d/input" > "$d/alt.log"
diff -u scan.log "$d/scan.log"
diff -u scan.log "$d/alt.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
