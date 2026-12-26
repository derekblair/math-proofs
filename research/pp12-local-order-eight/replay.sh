#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan independently; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 orbit.py > "$d/cases.txt" 2> "$d/orbits.log"
python3 independent_orbit.py > "$d/cases2.txt" 2> "$d/orbits2.log"
diff -u orbits.log "$d/orbits.log"
diff -u orbits2.log "$d/orbits2.log"
cmp "$d/cases.txt" "$d/cases2.txt"
C=$(awk '{print $1}' CASES.sha256)
test "$(sha256sum "$d/cases.txt"|awk '{print $1}')" = "$C"
"$d/scan" < "$d/cases.txt" > "$d/scan.log"
"$d/independently" < "$d/cases2.txt" > "$d/independent.log"
diff -u scan.log "$d/scan.log"
diff -u scan.log "$d/independent.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
