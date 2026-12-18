#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
p=$1;a=$2;ns=$3;D=k14-q1-signed-banks; B=tree/case-6-0.base;G=k12-q0-mod16/linear-group.txt
o=$D/p$p-a$a
exec 8>"$o.post.lock";flock -n 8
side=$(awk '{print $6}' "$o.bank.log")
[[ $side == 0 || $side == 1 ]]
case $p,$a in 5,0|7,0|7,1|9,1) ;; *)exit 2;;esac
m=$(( side ? 13-p : p-1 ))
if [[ $m == 6 ]];then expect=4496388;elif [[ $m == 8 ]];then expect=95548245;else exit 2;fi
count=$(wc -l <"$o.canonical-bank.tsv")
for ((i=0;i<ns;i++));do
 t="$o.post-$i"
 if [[ ! -f $t.pins || ! -s $t.log ]];then
  ./K14TransverseOneZeroPosting "$B" "$o.canonical-bank.tsv" "$p" "$side" 0 "$i" "$ns" >"$t.part" 2>"$t.log.part"
  grep -qxE "shard $i of $ns modes $count bank [0-9]+ signed-zero pairs [0-9]+ posting hits [0-9]+ joins [0-9]+ mass [0-9]+ pins [0-9]+" <(tail -1 "$t.log.part")
  mv "$t.part" "$t.pins";mv "$t.log.part" "$t.log"
 fi
 tail -1 "$t.log"
done >"$o.post-ledger.tsv"
awk -v N="$ns" -v B="$expect" -v P="$((46*count))" '{n++;b+=$8;p+=$11;j+=$16;k+=$20}END{if(n!=N||b!=B||p!=P)exit 2;print "all shards",n,"banks",b,"zero pairs",p,"joins",j,"pins",k}' "$o.post-ledger.tsv"
for ((i=0;i<ns;i++));do cat "$o.post-$i.pins";done >"$o.post-pins.part"
mv "$o.post-pins.part" "$o.post-pins"
./ExpandTransverseSignedOrbits 14 "$side" "$B" "$G" "$o.canonical-bank.tsv" "$o.post-pins" >"$o.post-expanded.part" 2>"$o.post-expansion.log"
mv "$o.post-expanded.part" "$o.post-expanded"
{ cat "$B";cat "$o.post-pins"; }|tree/M25OrbitBudget18 6 82 14 18 8 >"$o.post-orbits.part" 2>"$o.post-orbit.log"
mv "$o.post-orbits.part" "$o.post-orbits"
W14_TOTAL=18 tree/M25RankFiveOpposite 14 82 6 0 1 "$B" 8 <"$o.post-orbits" >"$o.post-opposite.part"
W14_TOTAL=18 ./TransverseOppositePlain 14 82 6 0 1 "$B" 8 <"$o.post-orbits" >"$o.post-plain.part"
cmp "$o.post-opposite.part" "$o.post-plain.part"
grep -qxE 'terminal 18 0 rows [0-9]+ tests [0-9]+ live [0-9]+' <(tail -1 "$o.post-opposite.part")
mv "$o.post-opposite.part" "$o.post-opposite.log";mv "$o.post-plain.part" "$o.post-plain"
cat "$o.post-orbit.log" "$o.post-expansion.log";tail -1 "$o.post-opposite.log"
