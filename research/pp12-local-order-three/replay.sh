#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan independently; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 census.py > "$d/census.txt" 2> "$d/CENSUS.log"
diff -u CENSUS.log "$d/CENSUS.log"
C=$(awk '{print $1}' CENSUS.sha256)
test "$(sha256sum "$d/census.txt"|awk '{print $1}')" = "$C"
"$d/scan" < "$d/census.txt" > "$d/TABLE.log"
diff -u TABLE.log "$d/TABLE.log"
python3 fourth.py "$d/census.txt" 627 > "$d/FOURTH.log"
diff -u FOURTH.log "$d/FOURTH.log"
"$d/independently" < "$d/census.txt" > "$d/INDEPENDENT.log" 2> "$d/FOURTH-INDEPENDENT.log"
diff -u TABLE.log "$d/INDEPENDENT.log"
diff -u FOURTH-INDEPENDENT.log "$d/FOURTH-INDEPENDENT.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
