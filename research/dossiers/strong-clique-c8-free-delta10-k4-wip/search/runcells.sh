#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
for c in "5 none" "6 none" "5 K2" "5 P3" "5 K3" "6 K2" "6 P3" "6 K3"; do
  until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 60; done
  echo "== $c $(date +%H:%M)"
  timeout 30000 prlimit --as=7000000000 nice -n 10 ../venv/bin/python cells.py $c 300
done
