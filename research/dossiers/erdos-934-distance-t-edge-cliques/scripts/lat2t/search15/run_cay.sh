#!/bin/bash
cd /var/tmp/e934/r14
ulimit -v 4000000
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2
nice -n 10 timeout 3000 python3 -u cay_search.py 2560 15 'AGL(1,29);AGL(1,31);PGL(2,7)xZ3;PSL(2,13);PGL(2,11);SL(2,11);AGL(1,37);PSL(2,11)xZ2' > ../r15/cay_s15b.log 2>&1
