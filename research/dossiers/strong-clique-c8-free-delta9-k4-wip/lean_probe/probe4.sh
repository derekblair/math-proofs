#!/bin/bash
# gate 0C probe (native): compile the K4D9P (Δ=9 port of K4D10G) checker and the heaviest-vector modules one at a time via
# k4d10/lean/c.sh (memacct gate, run_low_lean_candidate_v3.sh flock, VmHWM cap 1000 MiB). Restartable (RESUME=1).
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh
for m in K4D9P.H3.PtR0 K4D9P.H3.PtR1 K4D9P.H3.PtR2 K4D9P.H3.PtR3 K4D9P.H3.PtR4 K4D9P.H3.PtR5 K4D9P.H3.PtR6 K4D9P.H3.PtR7 K4D9P.H3.PtR8 K4D9P.H3.PtR9 K4D9P.H3.Up K4D9P.H3.Ctx K4D9P.H3.ProbePart K4D9P.H3.FullProbePart; do
  t0=$(date +%s); out=$(RESUME=1 SRC=$P/src ODIR=/tmp/K4D9P/olean $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t$hw\t$((t1-t0))s"; echo "$out" | rg -i "error" | head -3
done
echo "=== probe done $(date '+%F %T %Z')"
