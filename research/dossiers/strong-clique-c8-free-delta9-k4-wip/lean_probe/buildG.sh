#!/bin/bash
# gate 0C (native): Δ=9 port of the K4D10G graph-level soundness chain (check43_sound) in namespace K4D9P, SETUP=1 (Mathlib).
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh
for b in PathSpec TabSpec UpSpec UPathG UPathS World R1 Bits W Count Sound $EXTRA; do m=K4D9P.$b
  t0=$(date +%s); out=$(RESUME=1 NEED=1000 SETUP=1 SRC=$P/src ODIR=${K4D9P_ODIR:-/workspace/research/STRC6/k4d9_olean} $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))"; echo "$out" | rg "axioms" | head -5
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A8 | head -40; break; }
done
echo "=== buildG done $(date '+%F %T %Z')"
