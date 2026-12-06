#!/bin/sh
set -u
cd "$(dirname "$0")"
tag=$1 lo=$2 hi=$3 roster=$4 out=$5
mkdir -p "$out/tmp"
export TMPDIR="$out/tmp"
test "$(sha256sum "$roster"|awk '{print $1}')" = "$(awk '{print $1}' REPS.sha256)" || exit 3
python3 select.py "$roster" "$lo" "$hi" > "$out/input" || exit 3
awk -v a="$lo" -v b="$hi" -v k="$tag" 'BEGIN{i=a} {if($1!=i++||$2!=k)exit 1} END{if(i!=b)exit 1}' "$out/input" || exit 3
./scan < "$out/input" > "$out/primary.log" || exit 3
./alt < "$out/input" > "$out/independent.log" || exit 3
s=0
python3 audit.py "$out/primary.log" "$out/independent.log" "$out/input" > "$out/audit.log" || s=$?
if [ "$s" = 2 ]; then
 awk 'FNR==NR&&$1=="residual"{A[$2]=1;next}FNR!=NR&&($1 in A)' "$out/audit.log" "$out/input" > "$out/RESIDUAL.txt"
fi
if [ "$s" -eq 0 ] || [ "$s" -eq 2 ]; then
 (cd "$out";sha256sum input > INPUT.sha256;sha256sum primary.log independent.log audit.log INPUT.sha256 > RESULT.sha256)
 if [ "$s" -eq 2 ]; then (cd "$out";sha256sum RESIDUAL.txt >> RESULT.sha256);fi
 tar -czf "/tmp/PP12-K4-Adaptive-Pack-$tag-Stage.tar.gz" -C "$out"    primary.log independent.log audit.log INPUT.sha256 RESULT.sha256 $(test "$s" -eq 0 || echo RESIDUAL.txt)
 sha256sum "/tmp/PP12-K4-Adaptive-Pack-$tag-Stage.tar.gz"
 cat "$out/audit.log"
fi
exit "$s"
