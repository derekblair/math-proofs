#!/bin/bash
# one job at a time: cells34 then cells43 (both resumable from their jsonl)
cd /workspace/research/STRC6/k4d10/search
until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 30; done
timeout 80000 prlimit --as=6000000000 nice -n 12 ../venv/bin/python cells34.py >> cells34.out 2>&1
until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 30; done
timeout 80000 prlimit --as=6000000000 nice -n 12 ../venv/bin/python cells43.py 0 368 >> run43.out 2>&1
echo RUNQ_DONE >> run43.out
