#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
q=$1;[[ $q == 4 || $q == 5 ]]
if [[ $q == 4 ]];then input=${Q4_BATCH_SOURCE:-k12-q4-batch};else input=k12-q5-static;fi
d=k12-q$q-full;mkdir -p "$d"
exec 9>"$d/lock";flock -n 9||exit 72
base=tree/case-6-0.base
if [[ ! -s $d/gather.log ]];then
 python3 gather-k12-static-batches.py "$base" "k12-q$q-zero-atlas.tsv" "$input" "$d" "$q" >"$d/gather.part"
 mv "$d/gather.part" "$d/gather.log"
fi
cat "$d/gather.log"
if [[ ! -s $d/all-direct.log ]];then
 OPENBLAS_NUM_THREADS=1 python3 audit-k12-residue.py "$base" "$d" 1 "$q" >"$d/all-direct.part"
 mv "$d/all-direct.part" "$d/all-direct.log"
fi
tail -1 "$d/all-direct.log"
if [[ ! -s $d/orbit.log ]];then
 { cat "$base";cat "$d/residue-0.tsv"; } | tree/M25OrbitBudget18 6 82 12 18 8 >"$d/orbit.pins.part" 2>"$d/orbit.log.part"
 mv "$d/orbit.pins.part" "$d/orbit.pins";mv "$d/orbit.log.part" "$d/orbit.log"
fi
cat "$d/orbit.log"
if [[ ! -s $d/coverage.log ]];then
 n=$(awk 'END{print NR-1}' "$d/residue-0.tsv")
 python3 k12-signed-base-linear-group.py "$base" >"$d/linear-group.txt"
 ./AuditK12SignedOrbitCoverage "$base" "$d/linear-group.txt" "$d/orbit.pins" "$n" "$q" <"$d/residue-0.tsv" >"$d/coverage.part"
 mv "$d/coverage.part" "$d/coverage.log"
fi
cat "$d/coverage.log"
for ((i=0;i<16;i++));do
 w="$d/opposite-$i"
 if [[ ! -s $w.log ]];then
  W14_TOTAL=18 tree/M25RankFiveOpposite 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$w.part"
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$w.part")
  mv "$w.part" "$w.log"
 fi
 if [[ ! -s $w.plain ]];then
  W14_TOTAL=18 ./TransverseOppositePlain 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$w.plain.part"
  cmp "$w.plain.part" "$w.log";mv "$w.plain.part" "$w.plain"
 fi
 tail -1 "$w.log"
done >"$d/terminal.tsv"
awk -v n="$(wc -l <"$d/orbit.pins")" -v q="$q" '{r+=$5;t+=$7;l+=$9} END {if(r!=n)exit 2; print "count12-q"q,"rows",r,"tests",t,"live",l}' "$d/terminal.tsv"
