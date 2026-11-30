#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in translate direct; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 census.py > "$d/cases.txt"
python3 census.py independent > "$d/alt.txt"
cmp "$d/cases.txt" "$d/alt.txt"
test "$(sha256sum "$d/cases.txt"|awk '{print $1}')" = "$(awk '{print $1}' CASES.sha256)"
"$d/translate" < "$d/cases.txt" > "$d/scan.log"
"$d/direct" < "$d/alt.txt" > "$d/direct.log"
diff -u scan.log "$d/scan.log"
diff -u scan.log "$d/direct.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
