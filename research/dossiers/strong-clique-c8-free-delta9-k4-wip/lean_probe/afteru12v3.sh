#!/bin/bash
# afteru12v3: wait for afterb3v4 (F5 OK), then build f4_list (Usc13, C16fin, F4, AxF4). Native.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "[a]fterb3v4.sh" >/dev/null; do sleep 30; done
grep -q ALLDONE bldu12b.log || { echo "afteru12v3: u12 not done $(date)"; exit 1; }
grep -q "AFTERB3 END rc=0" afterb3v4.log || { echo "afteru12v3: afterb3 not ok $(date)"; exit 1; }
./bldc25b.sh f4_list.txt
echo "AFTERU12 END rc=$? $(date)"
