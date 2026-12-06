#!/bin/bash
# cell (6,1) E = 2, 3: Bridge, trees K4D9T2/T3, K4D9U6 certificates (b16), J/B2/B3/Cell; after qU6 (needs K4D9U6 + K4D9S.Graph);
# serial devk.sh/c.sh, RESUME (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "qU6.sh" >/dev/null; do sleep 30; done
grep -q "U6 ALL OK" devk_U6.log || { echo "U6 not OK"; exit 1; }
grep -q "S61 ALL OK" devk_S61.log || { echo "S61 not OK"; exit 1; }
export RESUME=1
./devk.sh $(cat buildW61_list.txt) && echo "W61 ALL OK $(date)"
