#!/bin/bash
# B6 (le42_of_cells6) + AxB6 after the (3,4) pipeline (B7) and the (6,1) chain (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "PIPE DONE" ../nu3/q34/qPipe.log && grep -q "CHAIN61 DONE" auto61.log; do
  pgrep -f qPipe.sh >/dev/null || grep -q "PIPE DONE" ../nu3/q34/qPipe.log || { echo "qPipe gone without PIPE DONE"; exit 1; }
  pgrep -f auto61.py >/dev/null || grep -q "CHAIN61 DONE" auto61.log || { echo "auto61 gone without DONE"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.B6 K4D9F.AxB6 > devk_B6.log 2>&1 && echo "B6 DONE $(date)"
