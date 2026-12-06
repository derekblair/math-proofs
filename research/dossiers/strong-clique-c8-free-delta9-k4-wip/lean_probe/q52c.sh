#!/bin/bash
# q52c: after q52b (K4D9U5 core) and the Ext job, build K4D9W52.Bridge + Ext5 via devk.sh.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f q52b.sh > /dev/null || pgrep -f "devk.sh K4D9W52.Ext" > /dev/null; do sleep 30; done
grep -q "U5 ALL OK" devk_U5.log || { echo "52C SKIP: U5 not OK $(date)"; exit 1; }
./devk.sh K4D9W52.Bridge K4D9W52.Ext5D K4D9W52.Ext5C0 K4D9W52.Ext5C1 K4D9W52.Ext5C2 K4D9W52.Ext5C3 K4D9W52.Ext5C4 K4D9W52.Ext5C5 K4D9W52.Ext5C6 K4D9W52.Ext5C7 K4D9W52.Ext5 && echo "52C OK $(date)" || echo "52C STOP $(date)"
