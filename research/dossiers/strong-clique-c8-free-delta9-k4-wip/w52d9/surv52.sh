#!/bin/bash
# (5,2) E = 5..10 genU(5) surveys (all T = 2 exterior shapes), sequential, nice 19 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/w52d9
for E in 5 6 7 8 9 10; do echo "== E=$E $(date +%T)"; E=$E timeout 3600 nice -n 19 python3 s52b.py 2>&1 | grep -v "^  job" | tail -3; done
echo "SURV52 DONE $(date)"
