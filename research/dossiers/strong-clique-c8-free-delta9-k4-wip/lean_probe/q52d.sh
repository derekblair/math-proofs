#!/bin/bash
# q52d: (5,2) certificates, band trees, J, B5..B9 (build52_list.txt), after q52c is OK and auto61 (the (6,1) chain) has exited.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f q52c.sh > /dev/null || pgrep -f auto61.py > /dev/null; do sleep 60; done
grep -q "52C OK" devk_52c.log || { echo "52D SKIP: 52C not OK $(date)"; exit 1; }
./devk.sh $(cat build52_list.txt) && echo "52D ALL OK $(date)" || echo "52D STOP $(date)"
