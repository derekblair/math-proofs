#!/bin/bash
# Generate (certsplit.py; certificates in exterior/certs/ or exterior/, VERDICT7 E2) and build all CH(n) certificate modules, n = 9..13.
# cert_chord_14.json is shipped for the record only: LADDER3 (ladder3.py) shows CH(14) is not needed, and no module uses it.
# Exits 1 at the first failure (native, Neon review pending). One Lean at a time via c.sh.
cd /workspace/research/STRC6/k4d10/exterior
L8=/workspace/research/STRC6/k4d10/lean
LOGF=/tmp/K4D10/buildch.log; : > $LOGF
for n in 9 10 11 12 13; do for L in $(seq 9 $n); do
  python3 certsplit.py $n $L $L8/src/K4D10S/CH >> $LOGF || { echo "FAILED certsplit $n $L" | tee -a $LOGF; exit 1; }
  k=0; while [ -f $L8/src/K4D10S/CH/N${n}L${L}S$k.lean ]; do
    r=$(cd $L8 && NEED=1000 SETUP=1 ./c.sh K4D10S.CH.N${n}L${L}S$k 2>&1 | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r" >> $LOGF
    echo "$r" | rg -q "rc=0 " || { echo "FAILED K4D10S.CH.N${n}L${L}S$k" | tee -a $LOGF; exit 1; }; k=$((k+1)); done
  r=$(cd $L8 && NEED=1000 SETUP=1 ./c.sh K4D10S.CH.N${n}L${L} 2>&1 | rg "VmHWM|rc=|error" | tr '\n' ' '); echo "$r" >> $LOGF
  echo "$r" | rg -q "rc=0 " || { echo "FAILED K4D10S.CH.N${n}L${L}" | tee -a $LOGF; exit 1; }
done; done
echo DONE >> $LOGF
