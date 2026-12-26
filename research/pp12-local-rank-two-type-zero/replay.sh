#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in free physical scan alt; do
 "${CXX:-c++}" -std=c++17 -O3 "$c.cpp" -o "$d/$c"
done
python3 type0.py emit "$d/cat"
"$d/free" < "$d/cat" > "$d/free.ids" 2> "$d/FREE.log"
diff -u FREE.log "$d/FREE.log"
python3 type0.py decode "$d/free.ids" > "$d/free.txt"
test "$(sha256sum "$d/free.txt"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)"
python3 physical.py "$d/free.txt" > "$d/phys" 2>"$d/CONVERT.log"
"$d/physical" < "$d/phys" > "$d/PHYSICAL.log"
diff -u CONVERT.log "$d/CONVERT.log"
diff -u PHYSICAL.log "$d/PHYSICAL.log"
run(){
 k=$1
 lo=$2
 hi=$3
 mkdir -p "$d/$k/tmp"
 export TMPDIR="$d/$k/tmp"
 python3 select.py "$d/free.txt" "$lo" "$hi" > "$d/$k/input"
 timeout "${SHARD_TIMEOUT:-240}s" "$d/scan" < "$d/$k/input" > "$d/$k/primary.log"
 timeout "${SHARD_TIMEOUT:-240}s" "$d/alt" < "$d/$k/input" > "$d/$k/independent.log"
 cmp "$d/$k/primary.log" "$d/$k/independent.log"
 cat results/"$k".primary-*.log | cmp "$d/$k/primary.log" -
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
wave a 0 2920 b 2920 5840
wave c 5840 8760 d 8760 11679
cat "$d/a/primary.log" "$d/b/primary.log" "$d/c/primary.log" "$d/d/primary.log" > "$d/full.log"
python3 audit.py 0 11679 "$d/full.log" > "$d/AGGREGATE.log"
diff -u AGGREGATE.log "$d/AGGREGATE.log"
"${LEAN:-lean}" Cert.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
