#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in free physical direct alt; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 type5.py emit "$d/catalog"
"$d/free" < "$d/catalog" > "$d/free.ids" 2>"$d/FREE.log"
diff -u FREE.log "$d/FREE.log"
python3 type5.py decode "$d/free.ids" > "$d/reps.txt"
test "$(sha256sum "$d/reps.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 physical.py "$d/reps.txt" > "$d/physical.cases" 2>"$d/COVERAGE.log"
"$d/physical" < "$d/physical.cases" > "$d/PHYSICAL.log"
diff -u COVERAGE.log "$d/COVERAGE.log"
diff -u PHYSICAL.log "$d/PHYSICAL.log"
"$d/direct" < "$d/reps.txt" > "$d/direct.log"
"$d/alt" < "$d/reps.txt" > "$d/alt.log"
diff -u direct.log "$d/direct.log"
diff -u direct.log "$d/alt.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
