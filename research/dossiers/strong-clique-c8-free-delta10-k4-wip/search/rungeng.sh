#!/bin/bash
cd /workspace/research/STRC6/k4d10/tools/nauty2_8_9
O=/workspace/research/STRC6/k4d10/search/dense
for a in "d7 8 20" "d7 9 20" "d7 10 30" "d7 11 30" "d7 12 40" "d7 13 40" "p 14 50" "p 15 50"; do
  set -- $a
  B=./genc8d7; [ $1 = p ] && B=./genc8
  echo "== $a $(date +%H:%M)"
  timeout 30000 nice -n 12 $B -c -D10 $2 $3:99 $O/q_$1_$2_$3.g6 2>&1 | tail -1
done
