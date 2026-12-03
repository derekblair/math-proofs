#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
for s in "365 368" "0 365"; do
  until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 60; done
  timeout 80000 prlimit --as=7000000000 nice -n 12 ../venv/bin/python cells43.py $s
done
