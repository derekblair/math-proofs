#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q1-mixed-mod16;mkdir -p "$d"
exec 9>"$d/lock";flock -n 9 || exit 72
base=tree/case-6-0.base
for ((i=0;i<16;i++));do
 if [[ ! -s k12-q1-mod16/residue-$i.tsv && ! -s k12-q1-shear-mod16/residue-$i.tsv ]];then
  echo "missing residue $i" >&2;exit 71
 fi
done
if [[ ! -s $d/input-ledger.tsv ]];then
 : >"$d/input-ledger.part"
 for ((i=0;i<16;i++));do
  p="$d/residue-$i.tsv"
  src=k12-q1-mod16/residue-$i.tsv; mode=unfiltered
  choice=k12-q1-shear-mod16/residue-$i.tsv
  if [[ ! -s $src || ( -e $p && $p -ef $choice ) ]];then src="$choice"; mode=shear; fi
  grep -qxE 'terminal( [0-9]+){7}' <(tail -1 "$src")
  if [[ -e "$p" ]];then cmp "$src" "$p";else ln "$src" "$p";fi
  printf '%s\t%s\t' "$i" "$mode" >>"$d/input-ledger.part"
  tail -1 "$src" >>"$d/input-ledger.part"
 done
 mv "$d/input-ledger.part" "$d/input-ledger.tsv"
fi
shards=();for ((i=0;i<16;i++));do shards+=("$d/residue-$i.tsv");done
expected=$(awk '{s+=$10}END{print s}' "$d/input-ledger.tsv")
if [[ ! -s $d/orbit.log ]];then
 { cat "$base"; cat "${shards[@]}"; } |tree/M25OrbitBudget18 6 82 12 18 8 >"$d/orbit.pins.part" 2>"$d/orbit.log.part"
 mv "$d/orbit.pins.part" "$d/orbit.pins";mv "$d/orbit.log.part" "$d/orbit.log"
fi
cat "$d/orbit.log"
if [[ ! -s $d/all-direct.log ]];then
 OPENBLAS_NUM_THREADS=1 python3 audit-k12-residue.py "$base" "$d" 16 1 >"$d/all-direct.part";mv "$d/all-direct.part" "$d/all-direct.log"
fi
tail -1 "$d/all-direct.log"
if [[ ! -s $d/orbit-independent.log ]];then
 python3 k12-signed-base-linear-group.py "$base" >"$d/linear-group.txt"
 cat "${shards[@]}" | ./AuditK12SignedOrbitCoverage "$base" "$d/linear-group.txt" "$d/orbit.pins" "$expected" 1 >"$d/orbit-independent.part"
 mv "$d/orbit-independent.part" "$d/orbit-independent.log"
fi
cat "$d/orbit-independent.log"
n=$(wc -l <"$d/orbit.pins")
python3 tree/audit-bank.py "$base" "$d/orbit.pins" 6 12 82 "$n" -1 >"$d/controls.log"
for ((i=0;i<16;i++));do
 s="$d/opposite-$i-of-16"
 if [[ ! -s $s.log ]];then
  W14_TOTAL=18 tree/M25RankFiveOpposite 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$s.part"
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$s.part")
  mv "$s.part" "$s.log"
 fi
 if [[ ! -s $s.plain ]];then
  W14_TOTAL=18 ./TransverseOppositePlain 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$s.part"
  cmp "$s.part" "$s.log";mv "$s.part" "$s.plain"
 fi
 tail -1 "$s.log"
done
for ((i=0;i<16;i++));do tail -1 "$d/opposite-$i-of-16.log";done >"$d/terminal.tsv"
awk -v n="$n" '{r+=$5;t+=$7;l+=$9} END {if(r!=n)exit 2; print "count12-q1 rows",r,"tests",t,"live",l}' "$d/terminal.tsv"
