#!/bin/bash
# Build all 261 emitted gen43 certificate vectors (lean/src/K4D10G/V/V<i>) one module at a time through build_vec.sh
# (memacct gate per module in lean/c.sh). Skips vectors whose Main olean exists. Stops at the first failure.
# native, Neon review pending.
cd /workspace/research/STRC6/k4d10/gen43cert
for i in $(seq ${1:-0} ${2:-260}); do
  [ -f /tmp/K4D10/olean/K4D10G/V/V$i/Main.olean ] && continue
  echo "=== V$i $(date +%H:%M:%S)"
  ./build_vec.sh V.V$i || { echo "STOP V$i"; exit 1; }
done
echo ALLV_DONE $(date +%H:%M:%S)
