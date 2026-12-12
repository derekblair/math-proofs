#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in covers independent_covers scan independently; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 catalog.py emit "$d/catalog" 2> "$d/catalogs.log"
"$d/covers" < "$d/catalog" > "$d/reps.ids" 2> "$d/census.log"
python3 catalog.py decode "$d/reps.ids" > "$d/reps.txt"
diff -u catalogs.log "$d/catalogs.log"
diff -u census.log "$d/census.log"
test "$(sha256sum "$d/reps.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 independent_census.py "$d/reps.txt" > "$d/physical" 2> "$d/coverage.log"
"$d/independent_covers" < "$d/physical" > "$d/independent_census.log"
diff -u coverage.log "$d/coverage.log"
diff -u independent_census.log "$d/independent_census.log"
"$d/scan" < "$d/reps.txt" > "$d/scan.log"
"$d/independently" < "$d/reps.txt" > "$d/independent.log"
diff -u scan.log "$d/scan.log"
diff -u scan.log "$d/independent.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
