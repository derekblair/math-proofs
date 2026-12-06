#!/bin/bash
# Assembly section of rebuild_all.sh, plus the Big34_9 certificate (K4D10Z) and the unconditional theorem (native, Neon review pending).
# Needs the earlier rebuild_all.sh sections (KGLow, K4D10S, K4D10M, K4D10G, bridge) built in /tmp/K4D10/olean.
set -e
L=/workspace/research/STRC6/k4d10/lean
cd $L
# Assembly (2026-12-02, native, Neon review pending): K4D10F frame/cells, K4D10V (5,2), K4D10W (7,0), K4D10X (6,0)/(6,1),
# K4D10Y (3,4) incl. the H8 Hamilton certificates, Main and Thm (conditional on Big34_9), in the topological order of
# assembly_modules.txt (regenerate with w60d10/asm_order.py; the H8/K75/tree sources with hamcert/gen8.py, pathcert/genk75.py,
# w60d10/split6.py+autoX.py, w70d10 and w52d10 generators). Compiled via cK.sh with KGN=1 KGL=1.
while read m k; do
  o=$(NEED=1000 SETUP=1 KGN=1 KGL=1 ./cK.sh $m 2>&1)
  r=$(echo "$o" | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done < assembly_modules.txt
# K4D10Z (Big34_9): core checker (Sound, Chk), certificate parts K4D10Z.P.* + Roots (big9/build_list.txt, compiled via
# big9/b9c.sh: core Lean with -DElab.async=false; sources from big9/gs9e.c -> trees.txt -> gen9.py -> gen9lean.py 400 4),
# survivor facts (Surv, big9/gensurv.py), Mathlib bridge (Norm, Bridge), Big9 (big34_9_holds) and Thm (unconditional).
B=$L/../big9
# Sound/Chk are core-only: plain c.sh, which passes -DElab.async=false (VERDICT7 E7: async elaboration aborts with
# "failed to create thread" under leancap).
for m in K4D10Z.Sound K4D10Z.Chk; do o=$(NEED=1000 ./c.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }; done
for m in K4D10Z.Root $(cat $B/build_list.txt) K4D10Z.Surv; do STOP=1 $B/b9c.sh $m || { echo "FAILED $m"; exit 1; }; done
o=$(NEED=1000 SETUP=1 ./c.sh K4D10Z.Norm 2>&1); echo "$o" | rg "VmHWM|rc=" || true; echo "$o" | rg -q "rc=0" || { echo "$o" | tail -20; exit 1; }
for m in K4D10Z.Bridge K4D10Z.Big9 K4D10Z.Thm; do
  o=$(NEED=1000 SETUP=1 KGN=1 KGL=1 ./cK.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=|axioms" | tr '\n' ' '); echo "$r"
  echo "$r" | rg -q "rc=0" || { echo "$o" | tail -20; echo "FAILED $m"; exit 1; }
done
echo ASM_DONE
