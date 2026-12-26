#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k14-q1-signed-banks; B=tree/case-6-0.base; G=k12-q0-mod16/linear-group.txt
for row in "$@";do
 read -r p a <<<"$row"; o="$D/p$p-a$a"; exec 8>"$o.seal-joint.lock"; flock -n 8||exit 72
 [[ -s $o.coverage.log && -s $o.canonical-bank.tsv ]]
 read -r side fz < <(awk '{print $6,$10}' "$o.bank.log")
 [[ $side == 0 || $side == 1 ]];[[ $fz == 0 || $fz == 1 ]]
 python3 transverse-joint-zero-orbit-plans.py "$B" "$G" "$o.canonical-bank.tsv" "$((1-fz))" "$o.joint-plan.tsv.part"
 mv "$o.joint-plan.tsv.part" "$o.joint-plan.tsv"
 [[ -s $o.joint-plan.tsv ]]
 if [[ ! -f $o.joint-pins || ! -s $o.joint.log ]];then
  ./RankSixTransverseConstrainedOrbit 14 1 "$p" "$a" "$side" "$B" "$o.joint-plan.tsv" >"$o.joint-pins.part" 2>"$o.joint-log.part"
  mv "$o.joint-pins.part" "$o.joint-pins";mv "$o.joint-log.part" "$o.joint.log"
 fi
 N=$(wc -l <"$o.joint-plan.tsv")
 grep -qxE "p $p a $a eligible fixed banks $N active nodes [0-9]+ moment-reject [0-9]+ parity-reject [0-9]+ joins [0-9]+ mass [0-9]+ signed pins [0-9]+" "$o.joint.log"
 ./ExpandTransverseSignedOrbits 14 "$side" "$B" "$G" "$o.canonical-bank.tsv" "$o.joint-pins" >"$o.joint-expanded.part" 2>"$o.joint-expanded-log.part"
 mv "$o.joint-expanded.part" "$o.joint-expanded";mv "$o.joint-expanded-log.part" "$o.joint-expanded.log"
 { cat "$B";cat "$o.joint-pins"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$o.joint-orbits.part" 2>"$o.joint-orbit-log.part"
 mv "$o.joint-orbits.part" "$o.joint-orbits";mv "$o.joint-orbit-log.part" "$o.joint-orbit.log"
 W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 0 1 "$B" 8 <"$o.joint-orbits" >"$o.joint-opposite.part"
 W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 0 1 "$B" 8 <"$o.joint-orbits" >"$o.joint-plain.part"
 cmp "$o.joint-opposite.part" "$o.joint-plain.part"
 grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$o.joint-opposite.part")
 mv "$o.joint-opposite.part" "$o.joint-opposite.log";mv "$o.joint-plain.part" "$o.joint-plain"
 cat "$o.joint.log" "$o.joint-expanded.log";tail -1 "$o.joint-opposite.log"
 flock -u 8; exec 8>&-
done
