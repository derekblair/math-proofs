#!/bin/bash
# afteru12: wait for the U12 chain (bldu12.log ALLDONE) and afterb3v2 (Lab11/F5 OK), then build f4_list (Usc13 route (a'), C16fin, F4, AxF4). Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "bldc25b.sh ../b3d9/usc13a/u12_list|[a]fterb3v2.sh" >/dev/null; do sleep 60; done
grep -q ALLDONE bldu12.log || { echo "afteru12: u12 not done $(date)"; exit 1; }
grep -q "AFTERB3 END rc=0" afterb3.log || { echo "afteru12: afterb3 not ok $(date)"; exit 1; }
./bldc25b.sh f4_list.txt
echo "AFTERU12 END rc=$? $(date)"
