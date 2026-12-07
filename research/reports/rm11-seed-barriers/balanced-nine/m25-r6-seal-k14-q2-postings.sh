#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=k14-q2-signed-banks; B=tree/case-6-0.base; G=k12-q0-mod16/linear-group.txt
p=$1; a=$2; f=$d/p$p-a$a; side=0
[[ $p == 9 || $p == 7 ]]; [[ $p == 9 ]] || side=1
exec 8>"$f.post-seal.lock";flock -n 8
[[ -f $f.post-pins && -s $f.coverage.log ]]
./ExpandTransverseSignedOrbits 14 "$side" "$B" "$G" "$f.canonical-bank.tsv" "$f.post-pins" >"$f.post-expanded.part" 2>"$f.post-expanded-log.part"
mv "$f.post-expanded.part" "$f.post-expanded";mv "$f.post-expanded-log.part" "$f.post-expanded.log"
{ cat "$B";cat "$f.post-pins"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$f.post-orbits.part" 2>"$f.post-orbit-log.part"
mv "$f.post-orbits.part" "$f.post-orbits";mv "$f.post-orbit-log.part" "$f.post-orbit.log"
W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 0 1 "$B" 8 <"$f.post-orbits" >"$f.post-opposite.part"
W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 0 1 "$B" 8 <"$f.post-orbits" >"$f.post-plain.part"
cmp "$f.post-opposite.part" "$f.post-plain.part"
grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$f.post-opposite.part")
mv "$f.post-opposite.part" "$f.post-opposite.log";mv "$f.post-plain.part" "$f.post-plain"
cat "$f.post-expanded.log" "$f.post-orbit.log";tail -1 "$f.post-opposite.log"
