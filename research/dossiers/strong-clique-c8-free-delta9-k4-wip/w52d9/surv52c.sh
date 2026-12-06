#!/bin/bash
cd /workspace/research/STRC6/k4d9/w52d9
for E in 5 6 7 8 9 10; do echo "== E=$E $(date +%T)"; E=$E timeout 3600 nice -n 19 python3 s52c.py 2>&1 | grep -v "^  job" | tail -3; done
echo "SURV52C DONE $(date)"
