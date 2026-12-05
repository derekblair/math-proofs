#!/bin/bash
# exp04 (native): exhaustive counts of C8-free, dense-free (no 7-set with >= 18 edges), max-degree <= 9 graphs, connected (-c) and all,
# via k4d10/tools/nauty2_8_9/genc8d7 (geng + exact hereditary prune). Used to size gate 0B ((2,5)/(1,6) list completeness).
G=${GENC8D7:-/workspace/research/STRC6/k4d10/tools/nauty2_8_9/genc8d7}
ulimit -v 1500000
for a in "8 16:30" "9 19:30" "10 22:30" "11 25:40"; do for c in -c ""; do
  echo "n,e=$a ${c:-all}: $(timeout 300 nice -n 19 $G -q $c -D9 $a 2>/dev/null | wc -l)"; done; done
