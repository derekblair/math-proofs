#!/bin/bash
# Deferred rerun of the cells34 JOBFAIL (K7-4_2+K3, F=K3). Waits for effective_free >= 6000 MB, then pauses
# gatepause + cells43 (so only one CP-SAT job runs), runs the job (prlimit 6 GB, 2 workers), resumes. native helper.
cd /workspace/research/STRC6/k4d10/search
while true; do
  ef=$(python3 /workspace/research/sched/memacct.py 2>/dev/null | tail -1 | sed -n 's/.*effective_free=\(-\?[0-9]*\) MB.*/\1/p')
  [ -n "$ef" ] && [ "$ef" -ge 6000 ] && break
  sleep 60
done
echo "$(date +%H:%M:%S) start ef=$ef"
pkill -STOP -f gatepause.sh; pkill -STOP -f "cells43.py|one_job.py"
SPEC=$(python3 -c "import json;s=json.load(open('rerun_k7m4_2.json'));s['workers']=2;s['timeout']=1800;print(json.dumps(s))")
prlimit --as=6000000000 nice -n 12 ../venv/bin/python one_job.py "$SPEC" > rerun_k7m4_2.out 2>&1
echo "$(date +%H:%M:%S) rc=$? $(cut -c1-200 rerun_k7m4_2.out | tail -1)"
pkill -CONT -f "cells43.py|one_job.py"; pkill -CONT -f gatepause.sh
