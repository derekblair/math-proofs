#!/bin/bash
# gate 0C (native): rebuild everything after a box replacement wiped /tmp. Oleans now live in /workspace/research/STRC6/k4d9_olean (outside the PR tree; c.sh RESUME markers stay in /tmp/K4D10/done, so after a replacement modules rebuild). One Lean at a time via k4d10/lean/c.sh (memacct gate,
# flock, 1000 MiB cap). Order: K4D10M.Cyc8/SL (Mathlib, read-only sources via src/K4D10M symlink) -> K4D9P Check/Cert/CtxT/CertX/AxX
# -> graph chain (buildG.sh) -> R6 + K25 (buildR6.sh) -> X1 (H1) -> X3 (q=10) -> X2. Restartable (RESUME markers). Stops at the first failure.
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh; cd $P
mkdir -p /tmp/K4D10/done /workspace/research/STRC6/k4d9_olean
one() { m=$1; t0=$(date +%s); out=$(RESUME=1 NEED=${2:-700} SETUP=$3 SRC=$P/src ODIR=${K4D9P_ODIR:-/workspace/research/STRC6/k4d9_olean} $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  echo -e "$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))"; echo "$out" | rg "axioms" -A1 | head -20
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A10 | head -60; echo "=== rebuild0C STOP $(date '+%F %T %Z')"; exit 1; }; }
one K4D10M.Cyc8 1000 S; one K4D10M.SL 1000 S
for b in Check Cert CtxT CertX AxX; do one K4D9P.$b; done
./buildG.sh > build_G.log 2>&1; tail -1 build_G.log; rg -q "rc=1|rc=99" build_G.log && { echo "=== rebuild0C STOP (buildG)"; exit 1; }
./buildR6.sh > build_R6.log 2>&1; tail -1 build_R6.log; rg -q "STOP" build_R6.log && exit 1
for N in X1 X3 X2; do ./buildX.sh $N > build_${N}_r2.log 2>&1; tail -1 build_${N}_r2.log; done
echo "=== rebuild0C done $(date '+%F %T %Z')"
