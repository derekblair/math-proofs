#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 30; done
timeout 80000 prlimit --as=6000000000 nice -n 12 ../venv/bin/python cells43.py 0 368 >> run43.out 2>&1
echo RUNQ2_DONE >> run43.out
