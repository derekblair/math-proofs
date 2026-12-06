#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
for a in "11 30 17 10" "13 40 17 10" "15 50 17 10" "10 25 17 10" "12 35 17 10" "14 45 17 10"; do
  until python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; do sleep 60; done
  echo "== $a $(date +%H:%M)"; timeout 7200 prlimit --as=4000000000 nice -n 10 python3 dense7.py $a 2>&1 | tail -2
done
