#!/bin/bash
# Big34_9 part build (native): memacct gate effective_free >= 0, then one core Lean (-DElab.async=false) via run_low_lean_candidate_v3.sh.
# Exit status 0 iff every module built (rc=0) within 1000 MiB VmHWM; STOP=1 stops at the first failure.
# RESUME=1 skips modules already built OK (marker in /tmp/K4D10/done newer than the source).
# Usage: [RESUME=1] [STOP=1] b9c.sh Module.Path ...   (oleans in /tmp/K4D10/olean; records "module rc wall peak" in /tmp/K4D10/b9/builds.tsv)
L=/workspace/research/STRC6/k4d10/lean; cd $L/src
LEANB=/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
fail=0
for m in "$@"; do
  f=${m//.//}.lean; o=/tmp/K4D10/olean/${m//.//}.olean; mkdir -p $(dirname $o) /tmp/K4D10/b9
  if [ -n "$RESUME" ] && [ -f /tmp/K4D10/done/$m ] && [ -f $o ] && [ /tmp/K4D10/done/$m -nt $f ]; then echo "resume: $m already built"; continue; fi
  for try in 1 2 3; do
  while true; do e=$(timeout 30 python3 /workspace/research/sched/memacct.py 2>&1 | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\).*/\1/p'); [ -n "$e" ] && [ "$e" -ge 0 ] && break; echo "gate eff=$e waiting" >&2; sleep 30; done
  s=$(date +%s)
  LEAN_PATH=/tmp/K4D10/olean /workspace/research/STRC6/run_low_lean_candidate_v3.sh ${NEED:-900} $LEANB -DElab.async=false -R . -o $o $f > /tmp/K4D10/$m.out 2>&1 &
  P=$!; $L/hwm.sh $P > /tmp/K4D10/$m.hwm; wait $P; rc=$?
  # environmental aborts (nondeterministic PANIC/thread creation under leancap): retry up to 3 times
  if [ $rc -ne 0 ] && [ $try -lt 3 ] && rg -q "INTERNAL PANIC: out of memory|failed to create thread" /tmp/K4D10/$m.out; then echo "environmental abort (try $try): retrying $m"; continue; fi
  break; done
  pk=$(rg -o 'LEAN_END rc=\S+ peak_anon_shmem=[0-9]+MB: .*'"${f//./\\.}" /workspace/research/STRC6/run_low_lean.log | tail -1 | sed -n 's/.*peak_anon_shmem=\([0-9]*\)MB.*/\1/p')
  h=$(sed -n 's/VmHWM_MiB=//p' /tmp/K4D10/$m.hwm | tail -1)
  echo -e "$m\t$rc\t$(( $(date +%s)-s ))\tanon=$pk\thwm=$h" | tee -a /tmp/K4D10/b9/builds.tsv
  if [ -n "$h" ] && [ "$h" -gt ${CAP:-1000} ]; then rm -f ${o%.olean}.*; echo "$(date '+%F %H:%M %Z') $m VmHWM $h MiB -> olean discarded (b9c.sh)" >> $L/notes/overcap.log; rc=99; fi
  [ $rc -eq 0 ] && { mkdir -p /tmp/K4D10/done; touch /tmp/K4D10/done/$m; }
  if [ $rc -ne 0 ]; then fail=$rc; head -20 /tmp/K4D10/$m.out; [ -n "$STOP" ] && exit $rc; fi
done
exit $fail   # VERDICT7 E8: 0 iff every module built within the cap
