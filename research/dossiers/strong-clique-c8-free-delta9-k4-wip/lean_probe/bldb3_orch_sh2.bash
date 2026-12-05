#!/bin/bash
# bldb3_orch v2 (replaces bldb3_orch.sh): two parallel bldb3b workers on disjoint leaf lists b3_next5a (N11D5-7 chunks)
# and b3_next5b (D10.G*), then b3_next5c (glue N11D5-7, Step10.*), then wait for the n11d89 worker, then b3_next4B
# (N11D8/9 glue, All11, Usc11). Lean itself stays one-at-a-time via the c.sh lock. Native.
cd /workspace/research/STRC6/k4d9/lean_probe
./bldb3b.sh ../b3d9/b3_next5a.txt > bldb3_w5a.log 2>&1 & pa=$!
./bldb3b.sh ../b3d9/b3_next5b.txt > bldb3_w5b.log 2>&1 & pb=$!
wait $pa; ra=$?; wait $pb; rb=$?
[ $ra -eq 0 ] && [ $rb -eq 0 ] || { echo "ORCH FAIL 5a/5b ($ra,$rb) $(date)"; exit 1; }
./bldb3b.sh ../b3d9/b3_next5c.txt || { echo "ORCH FAIL 5c $(date)"; exit 1; }
while pgrep -f "bldb3b.sh ../b3d9/n11d89_list" >/dev/null; do sleep 20; done
grep -q "B3 LIST DONE" bldn11b.log || { echo "ORCH FAIL worker2 $(date)"; exit 1; }
./bldb3b.sh ../b3d9/b3_next4B.txt || { echo "ORCH FAIL B $(date)"; exit 1; }
echo "ORCH DONE ok $(date)"
