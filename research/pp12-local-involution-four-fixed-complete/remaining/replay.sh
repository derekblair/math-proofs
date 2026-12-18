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
 test "$(sha256sum "$d/$k/input"|awk '{print $1}')" = "$(awk '{print $1}' "results/$k.INPUT.sha256")"
 awk -v a="$lo" -v b="$hi" -v k="$k" 'BEGIN{i=a} {if($1!=i++||$2!=k)exit 1} END{if(i!=b)exit 1}' "$d/$k/input"
 timeout "${SHARD_TIMEOUT:-250}s" "$d/scan" < "$d/$k/input" > "$d/$k/primary.log"
 timeout "${SHARD_TIMEOUT:-250}s" "$d/alt" < "$d/$k/input" > "$d/$k/independent.log"
 python3 audit.py "$d/$k/primary.log" "$d/$k/independent.log" "$d/$k/input" > "$d/$k/audit.log"
 for s in primary independent audit; do diff -u "results/$k.$s.log" "$d/$k/$s.log"; done
}
run 4 13234 23458 & A=$!
(run 1 978 5850 && run 2 5850 11118 && run 3 11118 13234) & B=$!
z=0
wait "$A" || z=1
wait "$B" || z=1
test "$z" -eq 0
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
