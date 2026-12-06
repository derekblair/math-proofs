#!/bin/bash
# Build the given modules in order, one at a time via cK.sh (memacct gate + runner flock); args: module names or
# @file (one module per line). Restartable: skips modules whose olean is newer than the source (no dependency
# tracking: delete stale oleans after regeneration). Over-cap (>1000 MiB) oleans deleted + logged in
# lean/notes/overcap.log. Log: logs/buildM.log. native, Neon review pending.
L=/workspace/research/STRC6/k4d10/lean; G=/workspace/research/STRC6/k4d10/gen43cert; LOG=$G/logs/buildM.log
mods=""; for a in "$@"; do if [ "${a:0:1}" = "@" ]; then mods="$mods $(cat ${a:1})"; else mods="$mods $a"; fi; done
for m in $mods; do
  f=$L/src/${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean
  [ -f $o ] && [ $o -nt $f ] && continue
  (cd $L && NEED=1000 SETUP=1 KGN=1 KGL=1 ./cK.sh $m > /tmp/K4D10/bM.$$.out 2>&1)
  h=$(rg -o "VmHWM_MiB=[0-9]+" /tmp/K4D10/bM.$$.out | tail -1 | cut -d= -f2); rc=$(rg -o "^rc=[0-9]+" /tmp/K4D10/bM.$$.out | tail -1)
  echo "$(date '+%H:%M:%S') $m $rc VmHWM=$h" >> $LOG
  if [ "${h:-0}" -gt 1000 ]; then rm -f $o; echo "$(date '+%F %H:%M PST') $m VmHWM=$h MiB (buildM; olean discarded)" >> $L/notes/overcap.log; echo "STOP overcap $m" >> $LOG; exit 1; fi
  [ "$rc" = "rc=0" ] || { cp /tmp/K4D10/bM.$$.out $G/logs/bM_fail.$$.out; echo "STOP $m" >> $LOG; exit 1; }
done
echo "BUILDM_DONE $(date '+%H:%M:%S')" >> $LOG
