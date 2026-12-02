#!/bin/bash
# Rebuild every K4D10 Lean artifact from persistent sources after a box replacement wipes /tmp (native, Neon review pending).
# Order: KGLow (Woodall) oleans -> K4D10S.ChordSound -> 116 CH certificate modules (exterior/buildch.sh) -> K4D10S.PathCert/PathOK/LQ.M0..M59/LQ.All/LQD -> K4D10M.*.
# All runs go through c.sh (memacct gate, one Lean at a time). Expect ~10 min.
set -e
L=/workspace/research/STRC6/k4d10/lean
$L/kglow_rebuild.sh
cd $L
NEED=1000 SETUP=1 ./c.sh K4D10S.ChordSound | rg "VmHWM|rc="
../exterior/buildch.sh; tail -1 /tmp/K4D10/buildch.log
for m in K4D10S.PathCert K4D10S.PathOK $(cat src/K4D10S/LQ_MODS.txt) K4D10S.LQ.All K4D10S.LQD; do
  r=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1 | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "FAILED $m"; exit 1; }
done
for m in Cyc8 Bridge CHM D2C DW LadA Ladder LadE LadU SL K4P Classes LQPath LemmaQ Class15 Axioms; do
  r=$(NEED=1000 SETUP=1 KGL=1 ./c.sh K4D10M.$m 2>&1 | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "FAILED K4D10M.$m"; exit 1; }
done
echo ALL_DONE
