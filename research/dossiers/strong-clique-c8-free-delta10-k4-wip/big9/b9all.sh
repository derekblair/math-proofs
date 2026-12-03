#!/bin/bash
# Build the Big34_9 certificate (K4D10Z core checker, Root, the 395 parts + Roots of build_list.txt, Surv) via b9c.sh; restartable
# (RESUME=1 skips modules already built OK) and stops at the first failure (native, Neon review pending). Afterwards build
# Norm/Bridge/Big9/Thm with lean/rebuild_asm.sh (or run rebuild_asm.sh alone, which includes these steps).
set -e
B="$(cd "$(dirname "$0")" && pwd)"; L=$B/../lean
for m in K4D10Z.Sound K4D10Z.Chk; do
  r=$(cd $L && RESUME=1 NEED=1000 ./c.sh $m 2>&1 | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"; echo "$r" | rg -q "rc=0" || { echo "FAILED $m"; exit 1; }
done
STOP=1 RESUME=1 "$B/b9c.sh" K4D10Z.Root $(cat "$B/build_list.txt") K4D10Z.Surv
echo ALLDONE
