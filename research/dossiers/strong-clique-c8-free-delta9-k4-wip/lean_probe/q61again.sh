#!/bin/bash
# rerun q61chain.sh (RESUME) once the current one has exited (after the UpSpec fix) (native)
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "q61chain.sh" >/dev/null; do sleep 30; done
mv devk_U6.log devk_U6_v2.log; mv devk_S61.log devk_S61_v3.log
./q61chain.sh
