#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q0-mod16
exec 7>"$d/opposite.lock";flock -n 7 || exit 72
while [[ ! -s $d/residue-15.tsv ]];do
 if flock -n "$d/lock" true;then bash run-k12-q0-chart.sh 16;else sleep 3;fi
done
sources=(); for ((i=0;i<16;i++));do
 s="$d/residue-$i.tsv"
 grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$s")
 sources+=("$s")
done
base=tree/case-6-0.base
if [[ ! -s $d/orbit.log ]];then
 { cat "$base"; cat "${sources[@]}"; } | tree/M25OrbitBudget18 6 82 12 18 8 >"$d/orbit.pins.part" 2>"$d/orbit.log.part"
 mv "$d/orbit.pins.part" "$d/orbit.pins"; mv "$d/orbit.log.part" "$d/orbit.log"
fi
cat "$d/orbit.log"
if [[ ! -s $d/all-direct.log ]];then
 OPENBLAS_NUM_THREADS=1 python3 audit-k12-residue.py "$base" "$d" 16 0 >"$d/all-direct.part"
 mv "$d/all-direct.part" "$d/all-direct.log"; tail -1 "$d/all-direct.log"
fi
n=$(wc -l <"$d/orbit.pins")
python3 tree/audit-bank.py "$base" "$d/orbit.pins" 6 12 82 "$n" -1 >"$d/controls.log"
for ((i=0;i<16;i++));do
 s="$d/opposite-$i-of-16"
 if [[ -s $s.log ]];then continue;fi
 W14_TOTAL=18 tree/M25RankFiveOpposite 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$s.part"
 grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$s.part")
 mv "$s.part" "$s.log";tail -1 "$s.log"
done
for ((i=0;i<16;i++));do tail -1 "$d/opposite-$i-of-16.log";done >"$d/terminal.tsv"
awk -v n="$n" '{r+=$5;t+=$7;l+=$9} END {if(r!=n)exit 2; print "count12-q0 rows",r,"tests",t,"live",l}' "$d/terminal.tsv"
