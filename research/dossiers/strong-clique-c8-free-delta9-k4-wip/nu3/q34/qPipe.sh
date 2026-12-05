#!/bin/bash
# (3,4) build pipeline after qB73: 9a, 55 (after q55e), then C34fin, B7, AxB7 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
while pgrep -f "qB73.sh" >/dev/null; do sleep 30; done
grep -q "ALL OK" ../../lean_probe/devk_B73.log || { echo "73 not OK"; exit 1; }
nice -n 5 python3 bldfam.py 9a 9a_modules.txt > ../../lean_probe/devk_B9a.log 2>&1 || { echo "9a FAILED"; exit 1; }
while pgrep -f "q55e.sh" >/dev/null; do sleep 30; done
grep -q "55 emitted" q55e.log || { echo "55 emission not done"; exit 1; }
nice -n 5 python3 bldfam.py 55 55_modules.txt > ../../lean_probe/devk_B55.log 2>&1 || { echo "55 FAILED"; exit 1; }
cd ../../lean_probe
./devk_full.sh K4D9F.C34fin K4D9F.B7 K4D9F.AxB7 > devk_B7.log 2>&1 || { echo "B7 FAILED"; exit 1; }
echo "PIPE DONE $(date)"
