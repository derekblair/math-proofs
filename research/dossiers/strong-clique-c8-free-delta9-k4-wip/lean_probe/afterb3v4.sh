#!/bin/bash
# afterb3v4: wait for bldb3b on b3_usc11 (S10.K, Usc11a, Usc11) to finish, require all three in bldb3.done, then build f5_list. Native.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "bldb3b.sh ../b3d9/b3_usc11" >/dev/null; do sleep 30; done
for m in K4D9B.S10.K K4D9B.Usc11a K4D9B.Usc11; do grep -qx "rc=0 $m" bldb3.done || { echo "afterb3v4: $m not done $(date)"; exit 1; }; done
./bldc25b.sh f5_list.txt
echo "AFTERB3 END rc=$? $(date)"
