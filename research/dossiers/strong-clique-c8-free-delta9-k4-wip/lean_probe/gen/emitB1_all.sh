#!/bin/bash
# emit all B1 vectors in ranges of 500 (restartable: skips ranges with an existing module list); native, Neon review pending
cd /workspace/research/STRC6/k4d9/lean_probe
for a in $(seq 20 500 4888); do b=$((a+500)); [ $b -gt 4888 ] && b=4888
  [ -f gen/b1_modules_${a}_${b}.txt ] && continue
  ulimit -v 4000000; nice -n 10 python3 gen/emitB1.py src $a $b > gen/emitB1_${a}_${b}.log 2>&1 || { echo "FAIL $a $b"; exit 1; }
  echo "done $a $b $(date +%T)"
done; echo ALLDONE
