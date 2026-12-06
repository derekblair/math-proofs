#!/bin/bash
# q52b: after the Bridge/Ext devk job, build the K4D9U5 core (buildU5_list.txt) one module at a time via devk.sh (c.sh flock + gate).
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "devk.sh K4D9W61.Bridge" > /dev/null; do sleep 30; done
./devk.sh $(cat buildU5_list.txt) && echo "U5 ALL OK $(date)" || echo "U5 STOP $(date)"
