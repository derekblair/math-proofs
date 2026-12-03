#!/bin/bash
# K4D9 interleaved build driver (copy of build9.sh, own progress file; shares the c.sh flock so still one Lean at a time) (native, Neon review pending). Usage: build9.sh LISTFILE [LOG]
# One Lean at a time through k4d10/lean/c.sh (memacct gate effective_free >= 0 before every module, flock runner, 1000 MiB cap:
# over-cap oleans are discarded and logged in k4d10/lean/notes/overcap.log, rc=99). Oleans in STRC6/k4d9_olean, RESUME
# markers in STRC6/k4d9_markers (non-volatile), so a restart skips finished modules. Stops at the first failing module.
# Never edit this file while it runs: replace it atomically (write a copy, then mv).
P=/workspace/research/STRC6/k4d9/lean_probe; C=/workspace/research/STRC6/k4d10/lean/c.sh; O=/workspace/research/STRC6/k4d9_olean
LIST=$1; LOG=${2:-$P/build9.log}; cd $P
n=$(grep -cv '^\s*$' $LIST); i=0
echo "=== build9 start $(date '+%F %T %Z') list=$LIST modules=$n" >> $LOG
while read -r m; do
  [ -z "$m" ] && continue; i=$((i+1))
  t0=$(date +%s); out=$(RESUME=1 NEED=1000 SETUP=1 SRC=$P/src ODIR=$O $C $m 2>&1); t1=$(date +%s)
  hw=$(echo "$out" | rg -o "VmHWM_MiB=[0-9]+" | tail -1); rc=$(echo "$out" | rg -o "^rc=[0-9]+" | tail -1)
  res=$(echo "$out" | rg -q "^resume:" && echo resumed || echo built)
  echo -e "$i/$n\t$m\t$rc\t${hw#VmHWM_MiB=}\t$((t1-t0))\t$res" >> $LOG
  echo "$i $n $m $(date +%s)" > $LOG.progress
  [ "$rc" = "rc=0" ] || { echo "$out" | rg -i "error" -A12 | head -80 >> $LOG; echo "=== build9 STOP $(date '+%F %T %Z') at $m" >> $LOG; exit 1; }
done < $LIST
echo "=== build9 done $(date '+%F %T %Z')" >> $LOG
