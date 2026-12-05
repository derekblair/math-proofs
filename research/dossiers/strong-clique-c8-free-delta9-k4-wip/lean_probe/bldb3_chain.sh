#!/bin/bash
# wait for the running bldb3 (pid $1) then build list $2 (native, Neon review pending)
cd /workspace/research/STRC6/k4d9/lean_probe
while kill -0 $1 2>/dev/null; do sleep 30; done
exec ./bldb3.sh $2
