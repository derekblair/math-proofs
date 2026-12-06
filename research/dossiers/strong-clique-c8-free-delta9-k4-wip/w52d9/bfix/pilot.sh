#!/bin/bash
export NEED=1000 SETUP=1 SRC=/workspace/research/STRC6/k4d9/lean_probe/src ODIR=/workspace/research/STRC6/k4d9_olean RESUME=1
for m in "$@"; do t0=$(date +%s); /workspace/research/STRC6/k4d10/lean/c.sh $m | grep -E "^(rc=|VmHWM)|error" | head -8; echo "secs=$(( $(date +%s)-t0 )) $m"; done
echo PILOT END
