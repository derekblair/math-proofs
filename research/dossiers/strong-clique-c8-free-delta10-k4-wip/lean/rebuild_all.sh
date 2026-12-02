#!/bin/bash
# Rebuild every K4D10 Lean artifact from persistent sources after a box replacement wipes /tmp (native, Neon review pending).
# Order: KGLow (Woodall) oleans -> K4D10S.ChordSound -> 116 CH certificate modules (exterior/buildch.sh) -> K4D10S.PathCert/PathOK/LQ.M0..M59/LQ.All/LQD -> K4D10M.*.
# K4D10G vector sources are generated: run gen43cert/emit_all.py and gen43cert/gen_noconf.py first (sha256 in gen43cert/V_SHA256.txt).
# All runs go through c.sh (memacct gate, one Lean at a time). Expect ~15 min.
set -e
L=/workspace/research/STRC6/k4d10/lean
$L/kglow_rebuild.sh
cd $L
NEED=1000 SETUP=1 ./c.sh K4D10S.ChordSound | rg "VmHWM|rc="
../exterior/buildch.sh; tail -1 /tmp/K4D10/buildch.log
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
[ -n "$SKIPV" ] || { for i in $(seq 0 260); do ../gen43cert/build_vec.sh V.V$i | tail -1; done; }
for j in $(seq 0 26) ; do m=K4D10G.V.NC$j
  o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done
o=$(NEED=1000 SETUP=1 ./c.sh K4D10G.V.All 2>&1); echo "$o" | rg "VmHWM|rc=|axioms"
echo ALL_DONE
