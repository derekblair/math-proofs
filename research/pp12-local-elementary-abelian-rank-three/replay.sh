#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in covers independent_covers direct translate; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 shapes.py > "$d/SHAPES.log"
diff -u SHAPES.log "$d/SHAPES.log"
python3 catalog.py emit "$d/cat" 2> "$d/CATALOG.log"
"$d/covers" < "$d/cat" > "$d/reps.ids" 2> "$d/CENSUS.log"
python3 catalog.py decode "$d/reps.ids" > "$d/reps.txt"
diff -u CATALOG.log "$d/CATALOG.log"
diff -u CENSUS.log "$d/CENSUS.log"
test "$(sha256sum "$d/reps.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 independent_census.py "$d/reps.txt" > "$d/physical" 2> "$d/COVERAGE.log"
"$d/independent_covers" < "$d/physical" > "$d/PHYSICAL.log"
diff -u COVERAGE.log "$d/COVERAGE.log"
diff -u PHYSICAL.log "$d/PHYSICAL.log"
"$d/direct" < "$d/reps.txt" > "$d/primary"
python3 stream.py "$d/reps.txt" > "$d/streams"
"$d/translate" < "$d/streams" > "$d/alt"
diff -u scan.log "$d/primary"
diff -u scan.log "$d/alt"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
