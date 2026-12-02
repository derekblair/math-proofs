#!/bin/bash
# Append a resumable K4D10G checkpoint line to LOG.md (native, Neon review pending).
G=/workspace/research/STRC6/k4d10/gen43cert
n=$(ls /tmp/K4D10/olean/K4D10G/V/V*/Main.olean 2>/dev/null | wc -l)
p=$(pgrep -f "bash ./build_allV.sh" | tr '\n' ' ')
mx=$(rg -o "VmHWM_MiB=[0-9]+" $G/logs/buildV.log | sort -t= -k2 -n | tail -1)
f=$(rg -c "FAILED|STOP" $G/logs/buildV.log)
echo "- $(date '+%Y-%m-%d %H:%M PST') CHECKPOINT K4D10G: vectors built $n/261 (Main oleans in /tmp/K4D10/olean/K4D10G/V), build_allV pid [${p}], max $mx, failures ${f:-0}. Soundness K4D10G.Sound done and pushed. Next: finish build_allV (restart: cd gen43cert && setsid nohup ./build_allV.sh >> logs/buildV.log 2>&1 &; it skips built vectors), then NC0..NC26 + V/All (gen_noconf.py; compile via devc.sh), then push and add K4D10G to rebuild_all.sh. ${1}" >> /workspace/research/LOG.md
