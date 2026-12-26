#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in census independent scan alt; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 model.py > "$d/PACKS.log"
diff -u PACKS.log "$d/PACKS.log"
python3 literal.py > "$d/PACK-REPS.txt"
diff -u PACK-REPS.txt "$d/PACK-REPS.txt"
python3 geometry.py "$d/PACK-REPS.txt" > "$d/GEOMETRY.log"
diff -u GEOMETRY.log "$d/GEOMETRY.log"
python3 catalog.py > "$d/catalog"
"$d/census" < "$d/catalog" > "$d/free.ids" 2> "$d/CENSUS.log"
diff -u CENSUS.log "$d/CENSUS.log"
python3 catalog.py "$d/free.ids" > "$d/free.txt"
test "$(sha256sum "$d/free.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 independent.py "$d/PACK-REPS.txt" "$d/free.txt" > "$d/phys"
"$d/independent" < "$d/phys" > "$d/INDEPENDENT.log"
diff -u INDEPENDENT.log "$d/INDEPENDENT.log"
run(){
 k=$1
 lo=$2
 hi=$3
 mkdir -p "$d/$k/tmp"
 export TMPDIR="$d/$k/tmp"
 python3 select.py "$d/free.txt" "$lo" "$hi" > "$d/$k/input"
 timeout "${SHARD_TIMEOUT:-300}s" "$d/scan" < "$d/$k/input" > "$d/$k/primary.log"
 timeout "${SHARD_TIMEOUT:-300}s" "$d/alt" < "$d/$k/input" > "$d/$k/independent.log"
 cmp "$d/$k/primary.log" "$d/$k/independent.log"
 diff -u "results/$k.primary.log" "$d/$k/primary.log"
 python3 audit.py "$lo" "$hi" "$d/$k/primary.log" > "$d/$k/audit.log"
 diff -u "results/$k.audit.log" "$d/$k/audit.log"
}
wave(){
 run "$1" "$2" "$3" & A=$!
 run "$4" "$5" "$6" & B=$!
 z=0
 wait "$A" || z=1
 wait "$B" || z=1
 return "$z"
}
wave a 23458 26104 b 26104 28750
wave c 28750 31396 d 31396 34042
cat "$d/a/primary.log" "$d/b/primary.log" "$d/c/primary.log" "$d/d/primary.log" > "$d/full.log"
python3 audit.py 23458 34042 "$d/full.log" > "$d/AGGREGATE.log"
diff -u AGGREGATE.log "$d/AGGREGATE.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
