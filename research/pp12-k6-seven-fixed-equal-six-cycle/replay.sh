#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 supports.py | cmp - SUPPORTS.log
python3 equal.py >"$d/roster" 2>"$d/PRIMARY.log"
cmp PRIMARY.log "$d/PRIMARY.log"
(cd "$d"; sha256sum -c "$OLDPWD/ROSTER.sha256")
python3 equal.py "$d/roster" 2>"$d/INDEPENDENT.log"
cmp INDEPENDENT.log "$d/INDEPENDENT.log"
python3 literal.py "$d/roster" | cmp - LITERAL.log
for c in scan alt;do "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c";done
awk '{print NR-1,$0}' "$d/roster" >"$d/input"
"$d/scan" <"$d/input" >"$d/scan.log"
"$d/alt" <"$d/input" >"$d/alt.log"
python3 audit.py "$d/scan.log" "$d/alt.log" "$d/input" >"$d/AUDIT.log"
for c in scan alt AUDIT;do cmp "$c.log" "$d/$c.log";done
echo PP12-F7-EQUAL-C6-COLD-PASS
