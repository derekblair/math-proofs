#!/bin/bash
# INDEP0AB: mass soundness runs (detached). D=9 and D=10, modes A (PWW 0, 0.97), C (VENN2 0/1), B (C8-free search).
cd /workspace/research/STRC6/k4d9/indep_0ab/src
for D in 9 10; do
 for s in 101 102 103; do
  PWW=0 timeout 1200 python3 sound70.py A $s 20000 $D
  PWW=0.97 timeout 1200 python3 sound70.py A $s 20000 $D
  timeout 1200 python3 sound70.py C $s 20000 $D
  VENN2=1 timeout 1200 python3 sound70.py C $s 20000 $D
 done
 timeout 1500 python3 sound70.py B 7 40 $D
done
