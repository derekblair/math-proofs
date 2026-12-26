#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q4-full; mkdir -p "$D"
exec 7>"$D/lock";flock -n 7||exit 72
B=tree/case-6-0.base
if [[ ! -s $D/residue-0.tsv ]];then
 [[ -s k14-q0-interior/residue-0.tsv && -s k14-q0-transverse/all.tsv ]]
 awk '/^pin /{print;n++} END{print "terminal 0 0 0 0 0",n,n}' k14-q0-interior/residue-0.tsv k14-q0-transverse/all.tsv >"$D/residue-0.part"
 mv "$D/residue-0.part" "$D/residue-0.tsv"
fi
if [[ ! -s $D/direct.log ]];then
 OPENBLAS_NUM_THREADS=1 python3 audit-k14-residue.py "$B" "$D" 1 4 14 >"$D/direct.part"
 mv "$D/direct.part" "$D/direct.log"
fi
cat "$D/direct.log"
if [[ ! -s $D/orbit.log ]];then
 { cat "$B";cat "$D/residue-0.tsv"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$D/orbit.pins.part" 2>"$D/orbit.log.part"
 mv "$D/orbit.pins.part" "$D/orbit.pins";mv "$D/orbit.log.part" "$D/orbit.log"
fi
cat "$D/orbit.log"
if [[ ! -s $D/coverage.log ]];then
 n=$(awk 'END{print NR-1}' "$D/residue-0.tsv")
 ./AuditK14SignedOrbitCoverage "$B" k12-q0-mod16/linear-group.txt "$D/orbit.pins" "$n" 4 <"$D/residue-0.tsv" >"$D/coverage.part"
 mv "$D/coverage.part" "$D/coverage.log"
fi
cat "$D/coverage.log"
for ((i=0;i<16;i++));do
 out="$D/opposite-$i"
 if [[ ! -s $out.log ]];then
  W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 "$i" 16 "$B" 8 <"$D/orbit.pins" >"$out.part"
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$out.part")
  mv "$out.part" "$out.log"
 fi
 if [[ ! -s $out.plain ]];then
  W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 "$i" 16 "$B" 8 <"$D/orbit.pins" >"$out.plain.part"
  cmp "$out.plain.part" "$out.log";mv "$out.plain.part" "$out.plain"
 fi
 tail -1 "$out.log"
done >"$D/terminal.tsv"
awk -v n="$(wc -l <"$D/orbit.pins")" '{r+=$5;t+=$7;l+=$9} END{if(r!=n)exit 2;print "k14-q4 rows",r,"tests",t,"live",l}' "$D/terminal.tsv"
