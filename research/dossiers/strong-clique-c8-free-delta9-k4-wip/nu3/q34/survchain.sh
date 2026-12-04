#!/bin/bash
# survey chain after surv73 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
while pgrep -f "surv3.py 73 " >/dev/null; do sleep 15; done
for t in 533 55 73p; do timeout 9000 nice -n 19 python3 surv3.py $t 0 999 > surv$t.txt 2>&1; done
