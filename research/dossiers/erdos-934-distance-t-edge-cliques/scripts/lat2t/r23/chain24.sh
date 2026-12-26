#!/bin/bash
# Waits for stage2e to finish, then runs stage2f on its survivors and timeouts, then the classifier.
cd "$(dirname "$0")"
while ! grep -q FINAL s2e15.log; do sleep 30; done
while [ ! -s /var/tmp/e934/r23_s2e15.pkl ]; do sleep 5; done
sleep 5
python3 s2f_par.py 8 300 2000000 > s2f15.log 2>&1
python3 classify24.py /var/tmp/e934/r24_s2f15.pkl > classify24.log 2>&1
