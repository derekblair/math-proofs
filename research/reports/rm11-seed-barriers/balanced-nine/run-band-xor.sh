#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
band=${1:?correction band}
[[ "$band" =~ ^1[012]$ ]]
lock="k10-12/band-$band.lock"
if [ "$band" = 12 ];then lock=k10-12/k12.lock;fi
exec 9>"$lock"
flock -n 9 || exit 0
while read -r j k w; do
  [[ "$k" = "$band" ]] || continue
  f="k10-12/results/$j-$k-0-1"
  [[ -s "$f-m31-packed-cache.log" || -s "$f-m31-right-xor-gate.log" ]] && continue
  if [[ "$j $k" = "13 11" || "$j $k" = "7 12" ]];then
   if python3 audit-shards.py "$j" "$k" 8 | grep -q '^terminal coverage;';then continue;fi
  fi
  { time bash run-local.sh "$j" "$k" "$w" 0 1 m31-right-xor-gate; } >"k10-12/diagnostics/$j-$k-xor-full.log" 2>&1 || { echo "failed $j $k $w"; exit 1; }
done <k10-12/local.jobs
echo "terminal correction band $band"
