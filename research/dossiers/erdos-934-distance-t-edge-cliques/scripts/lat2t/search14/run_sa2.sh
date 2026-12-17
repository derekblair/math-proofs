#!/bin/bash
# bipartite runs dropped: Cambie-Cames van Batenburg-de Joannis de Verclos-Kang Thm 7 (C_{2t+1}-free => < Delta^t edges) makes them futile
ulimit -v 4000000
export OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=3
for a in "6 440 0 900 2" "6 480 0 600 5" "7 700 0 900 3" "8 1040 0 600 4"; do
  nice -n 10 timeout 1200 python3 sa_search.py $a
done
