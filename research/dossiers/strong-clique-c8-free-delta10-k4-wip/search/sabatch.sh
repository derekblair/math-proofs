#!/bin/bash
cd /workspace/research/STRC6/k4d10/search
run(){ timeout 3000 prlimit --as=1000000000 nice -n 15 python3 sa.py "$@" > sa_runs/sa_$(echo "$@"|tr ' ' _).out 2>&1; }
(run 7 30 1 200000 random; run 10 36 1 300000 random; run 10 48 2 300000 random) &
(run 7 30 2 200000 hairy; run 10 40 3 300000 random; run 10 60 4 300000 random) &
(run 8 30 1 200000 random; run 10 44 5 300000 hairy; run 10 52 6 300000 random) &
wait
