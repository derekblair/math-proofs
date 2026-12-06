#!/bin/bash
# sequential gated build of the (2,5) modules; skips modules whose olean is newer than the source; stops at first failure.
P=/workspace/research/STRC6/k4d9/lean_probe
O=/workspace/research/STRC6/k4d9_olean
for m in $(cat "$1"); do
  f=$(echo $m | tr . /)
  if [ -f $O/$f.olean ] && [ $O/$f.olean -nt $P/src/$f.lean ]; then echo "skip $m"; continue; fi
  while true; do
    eff=$(timeout 30 python3 /workspace/research/sched/memacct.py | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p')
    [ -n "$eff" ] && [ "$eff" -ge 0 ] && break
    sleep 60
  done
  out=$($P/devk_full.sh $m 2>&1)
  echo "$out" | rg "^VmHWM|^rc=|error" | head -20
  echo "$(date +%H:%M:%S) $m done"
  echo "$out" | rg -q "^rc=0" || { echo "$out" | rg -A8 "error" | head -60; exit 1; }
done
echo ALLDONE
