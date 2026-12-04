#!/bin/bash
# 73 family Done+Fam via bldfam.py (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/nu3/q34
while pgrep -f "devk_full.sh" >/dev/null; do sleep 20; done
date; nice -n 5 python3 bldfam.py 73 73_modules_r.txt; date
