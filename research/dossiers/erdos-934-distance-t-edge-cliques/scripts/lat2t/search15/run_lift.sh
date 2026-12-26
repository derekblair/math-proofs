#!/bin/bash
cd /var/tmp/e934/r15
ulimit -v 4000000
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cat jobs.txt | xargs -P 3 -L 1 sh -c 'nice -n 10 timeout 600 python3 -u lift_search.py $0 $1 $2 $3 $4 $5' >> lift.log 2>&1
echo BATCH-DONE >> lift.log
