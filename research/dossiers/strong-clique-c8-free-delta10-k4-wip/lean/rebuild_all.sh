#!/bin/bash
# Rebuild every K4D10 Lean artifact from persistent sources after a box replacement wipes /tmp (native, Neon review pending).
# Order: KGLow (Woodall) oleans -> K4D10S.ChordSound -> 116 CH certificate modules (exterior/buildch.sh) -> K4D10S.PathCert/PathOK/LQ.M0..M59/LQ.All/LQD -> K4D10M.*.
# K4D10G vector sources (src/K4D10G/V: 3,944 .lean files + V_LIST.txt, not in the PR) are regenerated below if missing (gen43cert/emit_all.py +
# gen_noconf.py, ~80 s) and always checked against gen43cert/V_SHA256.txt (VERDICT7 E3).
# All runs go through c.sh/cK.sh/b9c.sh (memacct gate, one Lean at a time, per-module VmHWM cap 1000 MiB enforced). Stops at the
# first failure. A full run from empty olean dirs takes several hours (VERDICT7 clean rebuild: 7,381 Lean runs).
set -e
L=/workspace/research/STRC6/k4d10/lean
if [ ! -f $L/src/K4D10G/V/All.lean ]; then
  echo "generating K4D10G/V sources"; (cd $L/../gen43cert && VOUT=$L/src/K4D10G/V python3 emit_all.py | tail -1 && VOUT=$L/src/K4D10G/V python3 gen_noconf.py | tail -1); fi
(cd $L/src/K4D10G/V && sha256sum -c --quiet $L/../gen43cert/V_SHA256.txt) && echo "K4D10G/V sources match V_SHA256.txt"
$L/kglow_rebuild.sh
cd $L
o=$(NEED=1000 SETUP=1 ./c.sh K4D10S.ChordSound 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' ' || true); echo "$r"
echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED K4D10S.ChordSound"; exit 1; }
../exterior/buildch.sh || { tail -5 /tmp/K4D10/buildch.log; exit 1; }; tail -1 /tmp/K4D10/buildch.log
for m in K4D10S.PathCert K4D10S.PathOK $(cat src/K4D10S/LQ_MODS.txt) K4D10S.LQ.All K4D10S.LQD K4D10S.PathOKN $(cat src/K4D10S/K7_MODS.txt) K4D10S.K7.C K4D10S.K7D; do
  o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done
for m in Cyc8 Bridge CHM D2C DW LadA Ladder LadE LadU SL K4P Classes LQPath LemmaQ Class15 K7Path K7C K7Count Axioms; do
  o=$(NEED=1000 SETUP=1 KGL=1 ./c.sh K4D10M.$m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED K4D10M.$m"; exit 1; }
done
# K4D10G: check43 port, certificate checker, soundness chain; then all 261 vector certificates and the glue
for m in Check Cert CtxT PathSpec TabSpec UpSpec UPathG UPathS World R1 Bits W Count Sound SoundAx; do
  o=$(NEED=1000 SETUP=1 ./c.sh K4D10G.$m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED K4D10G.$m"; exit 1; }
done
[ -n "$SKIPV" ] || { for i in $(seq 0 260); do o=$(../gen43cert/build_vec.sh V.V$i 2>&1) || true; echo "$o" | tail -1
  echo "$o" | rg -q "^VEC_DONE V.V$i\$" || { echo "$o" | tail -20; echo "FAILED V.V$i"; exit 1; }; done; }
for j in $(seq 0 26) ; do m=K4D10G.V.NC$j
  o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done
o=$(NEED=1000 SETUP=1 ./c.sh K4D10G.V.All 2>&1); echo "$o" | rg "VmHWM|rc=|axioms" || true; echo "$o" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED K4D10G.V.All"; exit 1; }
# K4D10G (4,3) bridge B1-B5 (UCyc, QH, Box, Jobs, QTree/QT, QGlue, Cell, Q6, Cell43 -> cell43_d10, Axioms43), in the
# topological order of bridge_modules.txt (regenerate with gen43cert/bridge_order.py). Flag 1 = imports KGen: compiled via cK.sh
# with KGN=1 (needs the KGen oleans in /tmp/KGEN/olean, built from /workspace/research/STRC6/kgen).
while read m k; do
  if [ "$k" = 1 ]; then o=$(NEED=1000 SETUP=1 KGN=1 ./cK.sh $m 2>&1); else o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); fi
  r=$(echo "$o" | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done < bridge_modules.txt
# Assembly + Big34_9 (K4D10Z) + unconditional theorem: rebuild_asm.sh (can also be run alone once the earlier sections are built).
$L/rebuild_asm.sh
echo ALL_DONE
