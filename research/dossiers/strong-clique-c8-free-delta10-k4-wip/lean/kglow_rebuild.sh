#!/bin/bash
# Rebuild the Woodall (KGLow) oleans that K4D10M.D2C imports, plus KGLow.Staircase_Expand and KGLow.Step5Bipartite_Sharp
# (SHA256SUMS.extra; imported by the assembly), from the persistent source copy lean/kglow_src (9 files,
# SHA256SUMS; copied from the Woodall dossier at the commit in SOURCE_COMMIT.txt). Output: $KGLO (default
# /tmp/K4D10/kglow_olean). Each module goes through c.sh (memacct gate, one Lean at a time, VmHWM printed). Native.
set -e
L=/workspace/research/STRC6/k4d10/lean; export KGLO=${KGLO:-/tmp/K4D10/kglow_olean}
(cd $L/kglow_src && sha256sum -c --quiet SHA256SUMS && sha256sum -c --quiet SHA256SUMS.extra)
for m in Woodall_List Woodall_Path Woodall_OpenSeg Woodall_VineCore Woodall_VineExist Woodall_VineMin Woodall_VineAlt Woodall_Vine Woodall_Dirac; do
  r=$(NEED=1000 SETUP=1 SRC=$L/kglow_src ODIR=$KGLO $L/c.sh KGLow.$m 2>&1 | tee /tmp/K4D10/kglow_$m.log | rg "VmHWM|rc=" | tr '\n' ' ')
  echo "$r"; echo "$r" | rg -q "rc=0" || { echo "FAILED KGLow.$m (see /tmp/K4D10/kglow_$m.log)"; exit 1; }
done
# VERDICT7 E6: the two KGLow modules imported by the assembly (K4D10V/K4D10X Graph). They import KGen (Defs, CycleInterp_Main),
# so they go through cK.sh with KGN=1 (KGen oleans in /tmp/KGEN/olean, built from /workspace/research/STRC6/kgen).
for m in Staircase_Expand Step5Bipartite_Sharp; do
  r=$(NEED=1000 SETUP=1 KGN=1 SRC=$L/kglow_src ODIR=$KGLO $L/cK.sh KGLow.$m 2>&1 | tee /tmp/K4D10/kglow_$m.log | rg "VmHWM|rc=" | tr '\n' ' ')
  echo "$r"; echo "$r" | rg -q "rc=0" || { echo "FAILED KGLow.$m (see /tmp/K4D10/kglow_$m.log)"; exit 1; }
done
echo KGLOW_DONE
