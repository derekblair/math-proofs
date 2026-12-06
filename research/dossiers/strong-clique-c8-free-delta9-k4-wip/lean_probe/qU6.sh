#!/bin/bash
# K4D9U6 (NU=6 genU layer, witness-checked upEntries) after qS61; serial devk.sh/c.sh, RESUME (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "qS61.sh" >/dev/null; do sleep 30; done
export RESUME=1
./devk.sh $(cat buildU6_list.txt) && echo "U6 ALL OK $(date)"
