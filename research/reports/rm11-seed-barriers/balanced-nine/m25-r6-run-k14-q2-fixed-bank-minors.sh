#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q2-signed-banks;B=tree/case-6-0.base;G=k12-q0-mod16/linear-group.txt
exec 7>"$D/minor.lock";flock -n 7||exit 72
for x in '13 1' '11 2' '11 1' '11 0';do
 read -r p a <<<"$x"; o="$D/p$p-a$a"
 [[ -s $o.coverage.log ]]
 if [[ $p == 13 ]];then
  [[ -f $o.zero-orbit.pins && -s $o.zero-orbit.log ]]
  src="$o.zero-orbit.pins"
 else
  if [[ ! -f $o.constrained.pins || ! -s $o.constrained.log ]];then
   ./RankSixTransverseConstrainedSigned 14 2 "$p" "$a" 0 "$B" "$o.canonical-bank.tsv" >"$o.constrained.part" 2>"$o.constrained-log.part"
   mv "$o.constrained.part" "$o.constrained.pins";mv "$o.constrained-log.part" "$o.constrained.log"
  fi
  src="$o.constrained.pins"
 fi
 python3 rank-six-transverse-bank-orbits.py expand "$B" "$G" "$o.bank.tsv" "$src" "$o.expanded-pins.part"
 mv "$o.expanded-pins.part" "$o.expanded-pins"
 { cat "$B";cat "$o.expanded-pins"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$o.orbits.part" 2>"$o.orbit-log.part"
 mv "$o.orbits.part" "$o.orbits";mv "$o.orbit-log.part" "$o.orbit.log"
 W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 0 1 "$B" 8 <"$o.orbits" >"$o.opposite.part"
 W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 0 1 "$B" 8 <"$o.orbits" >"$o.plain.part"
 cmp "$o.opposite.part" "$o.plain.part"
 grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$o.opposite.part")
 mv "$o.opposite.part" "$o.opposite.log";mv "$o.plain.part" "$o.plain"
 printf '%s\n' "$o"; cat "$o.orbit.log"; tail -1 "$o.opposite.log"
done
