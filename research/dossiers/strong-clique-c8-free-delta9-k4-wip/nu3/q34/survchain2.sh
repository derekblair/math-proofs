#!/bin/bash
cd /workspace/research/STRC6/k4d9/nu3/q34
while pgrep -f "survchain.sh" >/dev/null; do sleep 15; done
for t in 7s 73e 73k; do timeout 9000 nice -n 19 python3 surv3.py $t 0 999 > surv$t.txt 2>&1; done
