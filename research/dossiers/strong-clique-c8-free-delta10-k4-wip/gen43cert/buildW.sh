#!/bin/bash
# Build K4D10W (Defs, Var, trees in w70d10/W_MODULES.txt order, then any extra args) one module at a time via cK.sh
# (memacct gate + runner flock). Restartable: skips modules whose olean is newer than the source. Over-cap (>1000 MiB)
# oleans are deleted and logged in lean/notes/overcap.log. native, Neon review pending.
L=/workspace/research/STRC6/k4d10/lean; G=/workspace/research/STRC6/k4d10/gen43cert; LOG=$G/logs/buildW.log
mods="K4D10W.Defs K4D10W.Var $(cat $G/../w70d10/W_MODULES.txt) $*"
for m in $mods; do
  f=$L/src/${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean
  [ -f $o ] && [ $o -nt $f ] && continue
  (cd $L && NEED=1000 SETUP=1 KGN=1 KGL=1 ./cK.sh $m > /tmp/K4D10/bW.out 2>&1)
  h=$(rg -o "VmHWM_MiB=[0-9]+" /tmp/K4D10/bW.out | tail -1 | cut -d= -f2); rc=$(rg -o "^rc=[0-9]+" /tmp/K4D10/bW.out | tail -1)
  echo "$(date '+%H:%M:%S') $m $rc VmHWM=$h" >> $LOG
  if [ "${h:-0}" -gt 1000 ]; then rm -f $o; echo "$(date '+%F %H:%M PST') $m VmHWM=$h MiB (buildW; olean discarded)" >> $L/notes/overcap.log; echo "STOP overcap $m" >> $LOG; exit 1; fi
  [ "$rc" = "rc=0" ] || { cp /tmp/K4D10/bW.out $G/logs/bW_fail.out; echo "STOP $m" >> $LOG; exit 1; }
done
echo "BUILDW_DONE $(date '+%H:%M:%S')" >> $LOG
