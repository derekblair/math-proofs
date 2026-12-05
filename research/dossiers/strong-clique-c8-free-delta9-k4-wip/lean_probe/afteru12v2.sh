#!/bin/bash
# afteru12v2: wait for the U12 split rebuild (bldu12b.log ALLDONE) and afterb3v3 (F5 OK), then build f4_list
# (Usc13, C16fin, F4, AxF4). Native.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "bldc25b.sh ../b3d9/usc13a/u12_list|[a]fterb3v3.sh" >/dev/null; do sleep 30; done
grep -q ALLDONE bldu12b.log || { echo "afteru12v2: u12 not done $(date)"; exit 1; }
grep -q "AFTERB3 END rc=0" afterb3v3.log || { echo "afteru12v2: afterb3 not ok $(date)"; exit 1; }
./bldc25b.sh f4_list.txt
echo "AFTERU12 END rc=$? $(date)"
