#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in count small independent_count direct alt; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 shapes.py > "$d/SHAPES.log"
python3 catalog.py emit "$d/cat" 2> "$d/CATALOG.log"
diff -u SHAPES.log "$d/SHAPES.log"
diff -u CATALOG.log "$d/CATALOG.log"
"$d/count" < "$d/cat" > "$d/COUNTS.log"
diff -u COUNTS.log "$d/COUNTS.log"
"$d/small" < "$d/cat" > "$d/small.ids" 2> "$d/SMALL-CENSUS.log"
python3 catalog.py decode "$d/small.ids" > "$d/small.txt"
diff -u SMALL-CENSUS.log "$d/SMALL-CENSUS.log"
test "$(sha256sum "$d/small.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 independent_catalog.py "$d/small.txt" > "$d/phys" 2> "$d/REP-COVERAGE.log"
"$d/independent_count" < "$d/phys" > "$d/PHYSICAL-COUNTS.log"
diff -u REP-COVERAGE.log "$d/REP-COVERAGE.log"
diff -u PHYSICAL-COUNTS.log "$d/PHYSICAL-COUNTS.log"
awk '{print $1,$3,$4,$5,$6}' "$d/COUNTS.log" | cmp - "$d/PHYSICAL-COUNTS.log"
"$d/direct" < "$d/small.txt" > "$d/direct.log"
"$d/alt" < "$d/small.txt" > "$d/alt.log"
diff -u direct.log "$d/direct.log"
diff -u direct.log "$d/alt.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
