#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
D=k16-q0-transverse
exec 7>"$D/solve.lock";flock -n 7||exit 72
base=tree/case-6-0.base
for p in 7 9 11 13;do
 f="$D/p$p";a=$(cat "$f.active");n=$(wc -l <"$f.orbit.tsv")
 for ((i=0;i<n;i++));do
  s="$f-$i"
  [[ ! -s $s.result ]]||continue
  ./K16TransverseConstrained "$p" "$a" "$i" "$((i+1))" "$f.orbit.tsv" 16 <"$base" >"$s.part" 2>"$s.stderr"
  grep -qxE "exact-shard $p $i $((i+1)) nodes [0-9]+ joins [0-9]+ mass [0-9]+ pins [0-9]+" <(tail -1 "$s.part")
  mv "$s.part" "$s.result"
 done
 echo "p$p done $n"
done
count=$(find "$D" -name '*.result' |wc -l);[[ $count == $(cat "$D"/p*.orbit.tsv |wc -l) ]]
for p in 7 9 11 13;do
 n=$(wc -l <"$D/p$p.orbit.tsv")
 for ((i=0;i<n;i++));do cat "$D/p$p-$i.result";done
done >"$D/all.part"
mv "$D/all.part" "$D/all.tsv"
awk '/^exact-shard /{n[$2]++;s[$2]+=$6;j[$2]+=$8;m[$2]+=$10;p[$2]+=$12}END{for(k in n)print k,n[k],s[k],j[k],m[k],p[k]}' "$D/all.tsv"|sort -n
