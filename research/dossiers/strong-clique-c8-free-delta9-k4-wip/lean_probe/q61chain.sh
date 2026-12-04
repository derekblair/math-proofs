#!/bin/bash
# cell (6,1) Lean chain (native, Neon review pending): K4D9U6 layer, then K4D9S (E <= 1), then the E = 2, 3 bands (qW61 list);
# serial devk.sh/c.sh (one Lean at a time; the c.sh lock interleaves with qPipe/build9), RESUME
cd /workspace/research/STRC6/k4d9/lean_probe
export RESUME=1
./devk.sh $(cat buildU6_list.txt) > devk_U6.log 2>&1 && echo "U6 ALL OK $(date)" >> devk_U6.log
./devk.sh $(cat buildS61_list.txt) > devk_S61.log 2>&1 && echo "S61 ALL OK $(date)" >> devk_S61.log
grep -q "U6 ALL OK" devk_U6.log && grep -q "S61 ALL OK" devk_S61.log || { echo "chain stopped: U6/S61 not OK $(date)"; exit 1; }
./devk.sh $(cat buildW61_list.txt) > devk_W61.log 2>&1 && echo "W61 ALL OK $(date)" >> devk_W61.log
grep -q "W61 ALL OK" devk_W61.log && echo "CHAIN61 DONE $(date)" || echo "chain stopped in W61 $(date)"
