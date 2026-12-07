#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
K=$1;Q=$2;limit=${3:-999}
[[ $K == 14 || $K == 16 ]]
((Q>=0&&Q<=18-K))
d=k$K-q$Q-generic-projected;mkdir -p "$d"
exec 7>"$d/lock";flock -n 7||exit 72
ulimit -v 2400000
[[ -x tree/M25RankSixSplitLift ]]||c++ -O3 -mpopcnt -std=c++20 tree/M25RankSixSplitLift.cpp -o tree/M25RankSixSplitLift
B=tree/case-6-0.base
export FILTER_ZERO=1 INDEX_JOIN=1 PROJECTED_XOR=1 PROJECTED_POSTINGS=1 PROJECTED_COUPLED=1
n=0
while read -r q z h p a q0 z0 h0 p0 a0 count;do
 ((z<64))||continue
 [[ $q == "$Q" && $q == "$q0" && $p == "$p0" && $a == "$a0" ]]
 ((n++))||true;((n<=limit))||break
 f="$d/p$p-a$a-z$z-h$h"
 if [[ ! -s $f.seed-log.gz ]];then
  if timeout 90s ./M25RankSixProjectedCoupled "$K" "$q" "$p" "$a" "$z" "$h" <"$B" 2>"$f.join.stderr" |gzip -n -1 >"$f.seed.part.gz";then
   gzip -dc "$f.seed.part.gz"|awk '/^filter /{print}' >"$f.join-summary.part"
   grep -q '^filter ' "$f.join-summary.part"
   mv "$f.seed.part.gz" "$f.seed-log.gz";mv "$f.join-summary.part" "$f.join-summary"
  else
   printf '%s\n' 'projected join unsealed; no exclusion' >"$f.blocked";continue
  fi
 fi
 if [[ ! -s $f.lift.log ]];then
  src(){ gzip -dc "$f.seed-log.gz"|awk -v n="6 0 $K $q $p $a $z $h" '$1=="seed"{print n substr($0,5)}';}
  if timeout 180s tree/M25RankSixSplitLift <(src) <"$B" >"$f.pins.part" 2>"$f.lift.part";then
   grep -qxE 'seeds [0-9]+ lifts [0-9]+ scalar [0-9]+ rank-six [0-9]+ signed pins [0-9]+ gauge fixed [0-9]+' <(tail -1 "$f.lift.part")
   mv "$f.pins.part" "$f.pins";mv "$f.lift.part" "$f.lift.log"
  else
   printf '%s\n' 'lift unsealed; no exclusion' >"$f.blocked";continue
  fi
 fi
 if [[ ! -s $f.opposite.log ]];then
  { cat "$B";cat "$f.pins"; }|tree/M25OrbitBudget18 6 82 "$K" 18 8 >"$f.orbits.part" 2>"$f.orbit.log.part"
  mv "$f.orbits.part" "$f.orbits";mv "$f.orbit.log.part" "$f.orbit.log"
  W14_TOTAL=18 tree/M25RankFiveOpposite "$K" 82 6 0 1 "$B" 8 <"$f.orbits" >"$f.opposite.part"
  grep -q '^terminal ' "$f.opposite.part"
  mv "$f.opposite.part" "$f.opposite.log"
 fi
 rm -f "$f.blocked"
 printf 'mode %s\n' "$f";cat "$f.join-summary" "$f.lift.log" "$f.orbit.log";tail -1 "$f.opposite.log"
done <"${JOBS_PATH:-k$K-q$Q-generic-jobs.tsv}"
