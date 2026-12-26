#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
j=${1:?chart};k=${2:?corrections};w=${3:?weight};n=${4:?shards}; v=${5:-m31-orbit-mask}
case "$v" in m31-orbit-mask|m31-phase-table|m31-right-three-planes) ;; *) exit 2;; esac
[[ "$j:$k:$w:$n" =~ ^[0-9]+:1[012]:[0-9]+:[0-9]+$ ]]
((n>=1 && n<=128 && (n & (n-1))==0))
grep -qx "$j $k $w" k10-12/local.jobs
exec 9>"k10-12/shard-$j-$k-of$n.lock"
flock -n 9 || exit 0
for ((h=0;h<n;h++));do
 f="k10-12/results/$j-$k-$h-$n-$v.log"
 if [[ -s "$f" ]];then continue;fi
 { time bash run-local-durable.sh "$j" "$k" "$w" "$h" "$n" "$v"; } >"k10-12/diagnostics/$j-$k-durable-shard$h-of$n-$v.log" 2>&1
done
echo "terminal $j $k $w $n"
