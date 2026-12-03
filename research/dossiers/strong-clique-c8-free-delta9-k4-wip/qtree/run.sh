#!/bin/bash
# Δ=9 Q-list completeness trees for 7-vertex Q, E = 10..17 (native). Output tree_<E>.txt, log tree.log.
cd /workspace/research/STRC6/k4d9/qtree
declare -A M=([10]=8 [11]=7 [12]=7 [13]=6 [14]=6 [15]=6 [16]=6 [17]=5)
for E in 17 16 15 14 13 12 11 10; do [ -s tree_$E.done ] && continue
  ulimit -v 2000000; nice -n 10 timeout 7200 ./q43tree $E ${M[$E]} 1 > tree_$E.txt 2>> tree.log && echo ok > tree_$E.done
done
