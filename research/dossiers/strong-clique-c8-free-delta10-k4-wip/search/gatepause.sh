#!/bin/bash
# pause (SIGSTOP) my k4d10 CP-SAT jobs while the memacct gate is negative; resume when >= 0. native helper.
while true; do
  if python3 /workspace/research/sched/memacct.py >/dev/null 2>&1; then
    pkill -CONT -f "cells43.py|cells34.py|one_job.py"
  else
    echo "$(date +%H:%M:%S) gate negative -> SIGSTOP" ; pkill -STOP -f "cells43.py|cells34.py|one_job.py"
  fi
  sleep 15
done
