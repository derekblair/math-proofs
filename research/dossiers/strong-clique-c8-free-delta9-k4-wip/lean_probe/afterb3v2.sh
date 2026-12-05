#!/bin/bash
# afterb3: wait for bldb3b (b3_next) and bldc25b to finish OK, then build Lab11, C25fin, F5, AxF5 (native)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "bldb3b.sh|bldc25b.sh c25_list" >/dev/null; do sleep 60; done
grep -q "B3 LIST DONE" bldb3_next.log || { echo "afterb3: bldb3 not done $(date)"; exit 1; }
grep -q "B3 FAIL" <(tail -3 bldb3_next.log) && { echo "afterb3: bldb3 failed"; exit 1; }
./bldc25b.sh f5_list.txt
echo "AFTERB3 END rc=$? $(date)"
