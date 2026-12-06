#!/bin/bash
# after qR7: K4D9F.C34 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "qR7.sh" >/dev/null; do sleep 20; done
while [ "$(timeout 30 python3 /workspace/research/sched/memacct.py | tail -1 | sed 's/.*effective_free=\(-\?[0-9]*\).*/\1/')" -lt 0 ]; do sleep 60; done
./devk_full.sh K4D9F.C34
