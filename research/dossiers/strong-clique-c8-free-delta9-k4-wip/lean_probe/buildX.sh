#!/bin/bash
# gate 0C (native): build one emitted CertX vector directory (K4D9P/<NAME>) module by module via k4d10/lean/c.sh
# (memacct gate, flock'd single Lean, 1000 MiB cap). Restartable (RESUME=1 markers). TSV: module rc VmHWM sec.
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh; N=$1; D=$P/src/K4D9P/$N
mods="$(ls $D/PtR*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V) Up Ctx $(ls $D/Part*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V) $(ls $D/Comb*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V)"
for b in $mods; do m=K4D9P.$N.$b
  t0=$(date +%s); out=$(RESUME=1 SRC=$P/src ODIR=${K4D9P_ODIR:-/workspace/research/STRC6/k4d9_olean} $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))"
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A5 | head -20; }
done
echo "=== buildX $N done $(date '+%F %T %Z')"
