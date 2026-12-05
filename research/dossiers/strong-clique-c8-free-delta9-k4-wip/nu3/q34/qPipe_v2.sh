#!/bin/bash
# qPipe_v2: (3,4) pipeline resume after the WD1 fix (run with WDSPLIT=1 so any re-emission uses CertW single-clause leaves):
# 9a (skipped if already ALL OK), 55, then C34fin, B7, AxB7 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
export WDSPLIT=1
grep -q "^ALL OK" ../../lean_probe/devk_B9a.log || { nice -n 5 python3 bldfam.py 9a 9a_modules.txt > ../../lean_probe/devk_B9a.log 2>&1 || { echo "9a FAILED"; exit 1; }; }
grep -q "55 emitted" q55e.log || { echo "55 emission not done"; exit 1; }
[ -f ../../lean_probe/devk_B55.log ] && mv ../../lean_probe/devk_B55.log ../../lean_probe/devk_B55.log.v1
nice -n 5 python3 bldfam.py 55 55_modules.txt > ../../lean_probe/devk_B55.log 2>&1 || { echo "55 FAILED"; exit 1; }
cd ../../lean_probe
./devk_full.sh K4D9F.C34fin K4D9F.B7 K4D9F.AxB7 > devk_B7.log 2>&1 || { echo "B7 FAILED"; exit 1; }
echo "PIPE DONE $(date)"
