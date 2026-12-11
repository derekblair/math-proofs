#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec 7>constrained.lock
flock -n 7 || exit 72
mkdir -p constrained
if ! test -x tree/M25OrbitBudget18;then c++ -O3 -mpopcnt -std=c++20 tree/M25OrbitBudget18.cpp -o tree/M25OrbitBudget18;fi
for t in TransverseConstrained TransverseInactive TransverseVOrbits;do
 if [[ ! -x $t || $t.cpp -nt $t ]];then c++ -O3 -mpopcnt -std=c++20 "$t.cpp" -o "$t";fi
done
base=tree/case-6-0.base
for p in 13 15;do
 if [[ ! -s inactive-$p.orbit.tsv ]];then
  ./TransverseInactive 18 0 "$p" 0 64 0 <"$base" >"inactive-$p.tsv.part"
  mv "inactive-$p.tsv.part" "inactive-$p.tsv"
  cat "$base" "inactive-$p.tsv" | ./TransverseVOrbits 6 82 18 18 8 >"inactive-$p.orbit.tsv.part"
  mv "inactive-$p.orbit.tsv.part" "inactive-$p.orbit.tsv"
 fi
done
lane(){
 local p=$1 count=$2 i s
 for ((i=0;i<count;i++));do
  s=constrained/p$p-$i
  if [[ -s $s.result ]];then continue;fi
  ./TransverseConstrained "$p" "$((18-p))" "$i" "$((i+1))" "inactive-$p.orbit.tsv" <"$base" >"$s.part" 2>"$s.stderr"
  grep -qxE "exact-shard $p $i $((i+1)) nodes [0-9]+ joins [0-9]+ mass [0-9]+ pins [0-9]+" <(tail -1 "$s.part")
  mv "$s.part" "$s.result"; tail -1 "$s.result"
 done
}
lane 13 33 & a=$!
lane 15 5 & b=$!
e=0;wait "$a"||e=1;wait "$b"||e=1;((e==0))
{ cat "$base"; for p in 13 15;do for f in constrained/p$p-*.result;do grep -E '^pin ' "$f"||true;done;done; } |
tree/M25OrbitBudget18 6 82 18 18 8 >constrained/orbits.part 2>constrained/orbits.log.part
mv constrained/orbits.part constrained/orbits.pins
mv constrained/orbits.log.part constrained/orbits.log
cat constrained/orbits.log
