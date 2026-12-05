#!/bin/bash
# DeltaLe trees (gendl4: lo threshold L, D-capped few): n=12 E=31 L=5, n=13 E=34 L=4, D=6..9 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/b3d9/dl3
for job in "12 7 31 5" "12 8 31 5" "12 9 31 5" "13 6 34 4" "13 7 34 4" "13 8 34 4" "13 9 34 4"; do set -- $job
  echo "start n $1 D $2 $(date +%H:%M:%S)"
  timeout 14400 nice -n 19 python3 gendl4.py $1 $2 t$1_$2.pkl $3 $4 || echo "FAIL n $1 D $2"
done
echo GEN1213 DONE $(date)
