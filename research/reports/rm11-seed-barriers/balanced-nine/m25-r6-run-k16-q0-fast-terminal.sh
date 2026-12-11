#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k16-q0-fast-terminal; mkdir -p "$D"
exec 7>"$D/lock";flock -n 7||exit 72
S=k16-q0-full; B=tree/case-6-0.base
[[ -s $S/coverage-linear.log && -s $S/direct.log && -s $S/orbit.pins ]]
grep -qx 'independent exhaustive signed orbit re-expansion 1687156 of 1687156 raw supports from 156015 distinct representatives' "$S/coverage-linear.log"
for ((i=0;i<16;i++)); do
 o="$D/opposite-$i"
 if [[ ! -s $o.log ]];then
  if [[ -s $S/opposite-$i.log ]];then cp "$S/opposite-$i.log" "$o.part"
  else
   W14_TOTAL=18 tree/M25RankFiveOpposite 16 82 6 "$i" 16 "$B" 8 <"$S/orbit.pins" >"$o.part"
  fi
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$o.part")
  mv "$o.part" "$o.log"
 fi
 if [[ ! -s $o.plain ]];then
  if [[ -s $S/opposite-$i.plain ]];then cp "$S/opposite-$i.plain" "$o.plain.part"
  else
   W14_TOTAL=18 ./TransverseOppositePlain 16 82 6 "$i" 16 "$B" 8 <"$S/orbit.pins" >"$o.plain.part"
  fi
  cmp "$o.plain.part" "$o.log"; mv "$o.plain.part" "$o.plain"
 fi
 tail -1 "$o.log"
done >"$D/terminal.part"
awk '{r+=$5;t+=$7;l+=$9} END{if(r!=156015)exit 2;print "k16-q0 rows",r,"tests",t,"live",l}' "$D/terminal.part"
mv "$D/terminal.part" "$D/terminal.tsv"
