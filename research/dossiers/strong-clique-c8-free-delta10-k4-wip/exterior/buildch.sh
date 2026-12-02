#!/bin/bash
# Generate and build all CH(n) certificate modules, n = 9..13 (native, Neon review pending). One Lean at a time via c.sh.
cd /workspace/research/STRC6/k4d10/exterior
L8=/workspace/research/STRC6/k4d10/lean
LOGF=/tmp/K4D10/buildch.log; : > $LOGF
for n in 9 10 11 12 13; do for L in $(seq 9 $n); do
  python3 certsplit.py $n $L $L8/src/K4D10S/CH >> $LOGF
  k=0; while [ -f $L8/src/K4D10S/CH/N${n}L${L}S$k.lean ]; do
    (cd $L8 && NEED=1000 SETUP=1 ./c.sh K4D10S.CH.N${n}L${L}S$k 2>&1 | rg "VmHWM|rc=" | tr '\n' ' '; echo) >> $LOGF; k=$((k+1)); done
  (cd $L8 && NEED=1000 SETUP=1 ./c.sh K4D10S.CH.N${n}L${L} 2>&1 | rg "VmHWM|rc=|error" | tr '\n' ' '; echo) >> $LOGF
done; done
echo DONE >> $LOGF
