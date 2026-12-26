#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q3-independent-transverse
exec 8>"$D/opposite.lock";flock -n 8||exit 72
S=tree/case-6-0.base
for x in '11 0' '11 1' '13 2';do
 read -r p a <<<"$x"; f="$D/p$p-a$a"
 if [[ $p == 13 ]];then
  [[ -f $f.zero-orbit-expanded-pins && -s $f.zero-orbit.log ]] || exit 2
  grep -qx 'active-zero orbit representatives 46' "$f.zero-orbit.log"
  grep -qxE "p $p a $a eligible fixed banks 1 active nodes [0-9]+ moment-reject [0-9]+ parity-reject [0-9]+ joins [0-9]+ mass [0-9]+ signed pins [0-9]+" <(tail -1 "$f.zero-orbit.log")
  pins="$f.zero-orbit-expanded-pins"; cert="$f.zero-orbit.log"
 else
  [[ -f $f.reexpanded-pins && -s $f.canonical.log ]] || exit 2
  grep -qxE "p $p a $a eligible fixed banks [0-9]+ active nodes [0-9]+ joins [0-9]+ mass [0-9]+ signed pins [0-9]+" "$f.canonical.log"
  pins="$f.reexpanded-pins"; cert="$f.canonical.log"
 fi
 { cat "$S"; cat "$pins"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$f.orbits.part" 2>"$f.orbit.log.part"
 mv "$f.orbits.part" "$f.orbits";mv "$f.orbit.log.part" "$f.orbit.log"
 W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 0 1 "$S" 8 <"$f.orbits" >"$f.opposite.part"
 W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 0 1 "$S" 8 <"$f.orbits" >"$f.plain.part"
 cmp "$f.opposite.part" "$f.plain.part"
 grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$f.opposite.part")
 mv "$f.opposite.part" "$f.opposite.log";mv "$f.plain.part" "$f.plain"
 cat "$cert" "$f.orbit.log";tail -1 "$f.opposite.log"
done
