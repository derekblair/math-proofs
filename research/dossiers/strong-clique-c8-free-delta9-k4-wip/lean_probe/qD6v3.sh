#!/bin/bash
# qD6v3 (waits on q52dr): D6 (le42_of_cells2_61_52 = D7 + openCell9_52) + AxD6 after qD7v2 and q52d. Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "D7 DONE" qD7v2.log && grep -q "52D ALL OK" devk_52d.log 2>/dev/null; do
  pgrep -f "[q]D7v2.sh" >/dev/null || grep -q "D7 DONE" qD7v2.log || { echo "qD7v2 gone without D7 DONE $(date)"; exit 1; }
  pgrep -f "[q]52dr.sh" >/dev/null || grep -q "52D ALL OK" devk_52d.log 2>/dev/null || { echo "q52d gone without OK $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.D6 K4D9F.AxD6 > devk_D6.log 2>&1 && echo "D6 DONE $(date)"
