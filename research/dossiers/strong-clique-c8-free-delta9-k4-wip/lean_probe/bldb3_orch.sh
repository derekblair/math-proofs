#!/bin/bash
# bldb3_orch: main bldb3b worker on b3_next4A (b3_next3 minus the 2nd worker's n11d89_list), then wait for the 2nd worker
# (n11d89_list) to finish OK, then b3_next4B (N11D8/N11D9 glue, All11, Usc11). Lists are disjoint. Native.
cd /workspace/research/STRC6/k4d9/lean_probe
./bldb3b.sh ../b3d9/b3_next4A.txt || { echo "ORCH FAIL A $(date)"; exit 1; }
while pgrep -f "bldb3b.sh ../b3d9/n11d89_list" >/dev/null; do sleep 20; done
grep -q "B3 LIST DONE" bldn11b.log || { echo "ORCH FAIL worker2 $(date)"; exit 1; }
./bldb3b.sh ../b3d9/b3_next4B.txt || { echo "ORCH FAIL B $(date)"; exit 1; }
echo "ORCH DONE ok $(date)"
