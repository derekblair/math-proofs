#!/bin/bash
# after devk_F8s: K4D9R Close/Cls3/Glue2 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "devk_full.sh K4D9U3.V.F8s" >/dev/null; do sleep 20; done
while [ "$(timeout 30 python3 /workspace/research/sched/memacct.py | tail -1 | sed 's/.*effective_free=\(-\?[0-9]*\).*/\1/')" -lt 0 ]; do sleep 60; done
./devk_full.sh K4D9R.Close K4D9R.Cls3 K4D9R.Glue2
