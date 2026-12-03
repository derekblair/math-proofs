#!/bin/bash
# gate 0C (native): R6 route — CertX (renamed helpers), R6B (Bool), R6 (graph, Mathlib), K25 certificate, axiom audit.
# One module at a time via k4d10/lean/c.sh (memacct gate, flock, 1000 MiB cap). Stops at the first failure. TSV: module rc VmHWM sec.
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh; D=$P/src/K4D9P/K25
one() { m=$1; t0=$(date +%s); out=$(RESUME=1 NEED=${2:-700} SETUP=$3 SRC=$P/src ODIR=${K4D9P_ODIR:-/workspace/research/STRC6/k4d9_olean} $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))"; echo "$out" | rg "axioms" -A1 | head -20
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A10 | head -60; echo "=== buildR6 STOP $(date '+%F %T %Z')"; exit 1; }; }
one K4D9P.CertX; one K4D9P.R6B; one K4D9P.R6 1000 S
for b in $(ls $D/PtR*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V) Up Ctx $(ls $D/Part*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V) $(ls $D/Comb*.lean | xargs -n1 basename | sed 's/.lean//' | sort -V); do one K4D9P.K25.$b; done
one K4D9P.K25.Final 1000 S; one K4D9P.AxR6 1000 S
echo "=== buildR6 done $(date '+%F %T %Z')"
