#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k12-q2-full; mkdir -p "$d"
exec 9>"$d/lock";flock -n 9 || exit 72
base=tree/case-6-0.base
shards=(); parts=()
for ((i=0;i<58;i++));do
 s="k12-q2-fixed/case-$i"
 [[ -s $s/summary && -s $s/residue-0.tsv ]]
 grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live 0' <(tail -1 "$s/opposite.log")
 shards+=("$s/residue-0.tsv");parts+=("$s/orbit.pins")
done
if [[ ! -s $d/case-ledger.tsv ]];then
 for ((i=0;i<58;i++));do
  printf '%s\t' "$i";tail -1 "${shards[i]}"
 done >"$d/case-ledger.part"
 mv "$d/case-ledger.part" "$d/case-ledger.tsv"
fi
if [[ ! -s $d/orbit.log ]];then
 { cat "$base";cat "${parts[@]}"; }|tree/M25OrbitBudget18 6 82 12 18 8 >"$d/orbit.pins.part" 2>"$d/orbit.log.part"
 mv "$d/orbit.pins.part" "$d/orbit.pins";mv "$d/orbit.log.part" "$d/orbit.log"
fi
cat "$d/orbit.log"
if [[ ! -s $d/coverage.log ]];then
 # Include the independent prior packed residue in the orbit-coverage audit.
 LC_ALL=C sort -u <(awk '/^pin /' "${shards[@]}" k12-q2-pilot/residue-0.tsv) >"$d/coverage-input.part"
 n=$(wc -l <"$d/coverage-input.part")
 python3 k12-signed-base-linear-group.py "$base" >"$d/linear-group.txt"
 ./AuditK12SignedOrbitCoverage "$base" "$d/linear-group.txt" "$d/orbit.pins" "$n" 2 <"$d/coverage-input.part" >"$d/coverage.part"
 mv "$d/coverage-input.part" "$d/coverage-input.tsv";mv "$d/coverage.part" "$d/coverage.log"
fi
cat "$d/coverage.log"
for ((i=0;i<16;i++));do
 w="$d/opposite-$i"
 if [[ ! -s $w.log ]];then
  W14_TOTAL=18 tree/M25RankFiveOpposite 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$w.part"
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live 0" <(tail -1 "$w.part")
  mv "$w.part" "$w.log"
 fi
 W14_TOTAL=18 ./TransverseOppositePlain 12 82 6 "$i" 16 "$base" 8 <"$d/orbit.pins" >"$w.plain.part"
 cmp "$w.plain.part" "$w.log";mv "$w.plain.part" "$w.plain"
 tail -1 "$w.log"
done >"$d/terminal.tsv"
awk -v n="$(wc -l <"$d/orbit.pins")" '{r+=$5;t+=$7;l+=$9} END {if(r!=n||l)exit 2; print "count12-q2 rows",r,"tests",t,"live",l}' "$d/terminal.tsv"
