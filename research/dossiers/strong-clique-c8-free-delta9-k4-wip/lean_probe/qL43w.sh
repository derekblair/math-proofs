#!/bin/bash
# qL43w: wait for my B7 profile run (w52d9/bfix/prof.sh) to release the Lean lock, then run qL43.sh (resume L43).
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "[b]fix/prof.sh|[.]/prof.sh" >/dev/null; do sleep 30; done
./qL43.sh
