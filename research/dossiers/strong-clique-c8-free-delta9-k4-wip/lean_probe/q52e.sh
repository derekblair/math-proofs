#!/bin/bash
# q52e: H5 (le42_of_cells5) + AxH5 after B6 (qB6) and the (5,2) chain (q52d) (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "B6 DONE" qB6.log && grep -q "52D ALL OK" devk_52d.log; do
  pgrep -f qB6.sh >/dev/null || grep -q "B6 DONE" qB6.log || { echo "qB6 gone without B6 DONE $(date)"; exit 1; }
  pgrep -f q52d.sh >/dev/null || grep -q "52D ALL OK" devk_52d.log || { echo "q52d gone without OK $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.H5 K4D9F.AxH5 > devk_H5.log 2>&1 && echo "H5 DONE $(date)"
