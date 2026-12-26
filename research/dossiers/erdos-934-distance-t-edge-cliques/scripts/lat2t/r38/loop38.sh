#!/bin/bash
# Round 38: alternate lp38 (global LP) and refine38 (true negative margins of stage2-killed support profiles).
export OMP_NUM_THREADS=1 TL=90
PY=/var/tmp/e934/venv_opt/bin/python
for it in 1 2 3 4 5 6 7 8 9 10 11 12; do
  $PY lp38.py > /var/tmp/e934/r38_lp_it$it.log 2>&1
  grep -E "^max" /var/tmp/e934/r38_lp_it$it.log | sed "s/^/it$it /"
  R=$(grep REFINE /var/tmp/e934/r38_lp_it$it.log | awk '{print $2}')
  [ -z "$R" ] && { echo "it$it no refinement needed"; break; }
  $PY refine38.py $R 3 > /var/tmp/e934/r38_ref_it$it.log 2>&1
  cat /var/tmp/e934/r38_ref_it$it.log | sed "s/^/it$it ref /"
done
