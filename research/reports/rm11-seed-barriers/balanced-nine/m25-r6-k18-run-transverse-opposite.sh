#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
exec 9>opposite.lock
flock -n 9 || exit 72
[[ -f constrained/orbits.log && -f constrained/orbits.pins ]]
n=$(wc -l <constrained/orbits.pins)
readarray -t shard_files < <(find constrained -name 'p*-*.result' -type f | sort -V)
[[ ${#shard_files[@]} == 38 ]]
awk '/^exact-shard /{print}' "${shard_files[@]}" >constrained/shard-summary.tsv
python3 tree/audit-bank.py tree/case-6-0.base constrained/orbits.pins 6 18 82 "$n" "$n" >constrained/pin-audit.log
test -x tree/M25RankFiveOpposite ||
 c++ -std=c++20 -O3 -mpopcnt tree/M25RankFiveOpposite.cpp -o tree/M25RankFiveOpposite
lane(){
 local i f
 for ((i=$1;i<16;i+=2));do
  f=constrained/opposite-$i-of-16
  if [[ -s $f.log ]];then continue;fi
  W14_TOTAL=18 tree/M25RankFiveOpposite 18 82 6 "$i" 16 tree/case-6-0.base 8 <constrained/orbits.pins >"$f.part"
  grep -qxE "terminal 18 $i rows [0-9]+ tests [0-9]+ live [0-9]+" <(tail -1 "$f.part")
  mv "$f.part" "$f.log";tail -1 "$f.log"
 done
}
lane 0 & a=$!
lane 1 & b=$!
e=0;wait "$a"||e=1;wait "$b"||e=1;((e==0))
for ((i=0;i<16;i++));do tail -1 "constrained/opposite-$i-of-16.log";done >constrained/opposite-summary.tsv
awk -v n="$n" '{r+=$5;t+=$7;l+=$9} END {if(r!=n||t!=n)exit 2; print "transverse-opposite rows",r,"tests",t,"live",l}' constrained/opposite-summary.tsv
