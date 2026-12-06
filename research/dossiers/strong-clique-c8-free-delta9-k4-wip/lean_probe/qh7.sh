#!/bin/bash
# qh7: after the K4D9H7 classification list, build the full K4D9H7 list (trees, groups, TAll) (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "H7 LIST DONE" bldh7_cls.log; do
  grep -q "H7 FAIL" bldh7_cls.log && { echo "cls failed $(date)"; exit 1; }
  sleep 20; done
./bldh7.sh ../w70d9/h7_all.txt > bldh7_all.log 2>&1
tail -1 bldh7_all.log
