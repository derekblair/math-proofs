#!/bin/bash
# qD7: D7 (le42_of_cells7_61 = B8 + openCell9_61, (3,4) kept open) + AxD7 after the (6,1) chain (auto61) (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "CHAIN61 DONE" auto61.log; do
  pgrep -f auto61.py >/dev/null || grep -q "CHAIN61 DONE" auto61.log || { echo "auto61 gone without DONE $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.D7 K4D9F.AxD7 > devk_D7.log 2>&1 && echo "D7 DONE $(date)"
