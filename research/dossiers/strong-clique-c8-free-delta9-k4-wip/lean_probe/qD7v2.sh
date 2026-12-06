#!/bin/bash
# qD7v2: D7 (le42_of_cells3_61 = F4 + openCell9_61) + AxD7 after auto61b (W61 tail after the B3 split). Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "CHAIN61 DONE" auto61.log; do
  pgrep -f "[a]uto61b2.sh" >/dev/null || grep -q "CHAIN61 DONE" auto61.log || { echo "auto61b2 gone without DONE $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.D7 K4D9F.AxD7 > devk_D7.log 2>&1 && echo "D7 DONE $(date)"
