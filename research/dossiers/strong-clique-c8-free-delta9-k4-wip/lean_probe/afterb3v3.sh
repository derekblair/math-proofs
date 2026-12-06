#!/bin/bash
# afterb3v3: wait for bldb3_orch (+ 2nd worker) to finish OK, then build f5_list (Lab11, C25fin, F5, AxF5). Native.
cd /workspace/research/STRC6/k4d9/lean_probe
while pgrep -f "[b]ldb3_orch.sh|bldb3b.sh ../b3d9/n11d89_list" >/dev/null; do sleep 30; done
grep -q "ORCH DONE ok" bldb3_orch.log || { echo "afterb3v3: orch not ok $(date)"; exit 1; }
./bldc25b.sh f5_list.txt
echo "AFTERB3 END rc=$? $(date)"
