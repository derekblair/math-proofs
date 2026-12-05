#!/bin/bash
# qL43: after build9 on buildB1_list finishes ("build9 done"), build buildL43_list (L43 J/E trees, Cell43.Main9, C43, Main12). Native.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "[b]uild9.sh /workspace/research/STRC6/k4d9/lean_probe/buildB1_list.txt" >/dev/null; do sleep 60; done
tail -n 1 build9_buildB1.log | grep -q "build9 done" || { echo "B1 not done $(date)"; exit 1; }
./build9.sh /workspace/research/STRC6/k4d9/lean_probe/buildL43_list.txt /workspace/research/STRC6/k4d9/lean_probe/build9_L43.log
tail -n 1 build9_L43.log | grep -q "build9 done" && echo "L43 DONE $(date)" || echo "L43 FAILED $(date)"
