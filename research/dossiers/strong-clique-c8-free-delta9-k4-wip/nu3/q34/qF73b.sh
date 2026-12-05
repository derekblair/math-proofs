#!/bin/bash
# (3,4) family builds: 7s Fam (range-split), then 73 Done+Fam (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "devk_full.sh" >/dev/null; do sleep 20; done
while [ "$(timeout 30 python3 /workspace/research/sched/memacct.py | tail -1 | sed 's/.*effective_free=\(-\?[0-9]*\).*/\1/')" -lt 0 ]; do sleep 60; done
date
./devk_full.sh $(grep "^K4D9R.Fam" ../nu3/q34/7s_modules.txt) $(cat ../nu3/q34/73_modules.txt)
date
