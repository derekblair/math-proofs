#!/bin/bash
# gate 0C/0A (native): K4D9A rule lemmas (Mathlib) + their K4D10M deps, one Lean at a time via c.sh (gate, flock, cap). Stops at first failure.
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh; O=/workspace/research/STRC6/k4d9_olean
for m in ${DEPS-K4D10M.K4P K4D10M.Classes K4D10M.Class15} $MODS; do
  t0=$(date +%s); out=$(RESUME=1 NEED=1000 SETUP=1 SRC=$P/src ODIR=$O $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))"; echo "$out" | rg "axioms" -A1 | head -20
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A12 | head -80; echo "=== buildA STOP $(date '+%F %T %Z')"; exit 1; }
done
echo "=== buildA done $(date '+%F %T %Z')"
