#!/bin/bash
# Pause build_allV (kill it; on restart it skips finished vectors), compile one dev module via c.sh, resume build_allV.
# Keeps one Lean process at a time. native, Neon review pending.
G=/workspace/research/STRC6/k4d10/gen43cert
for i in $(seq 1 600); do
  pkill -f "bash ./build_allV.sh"; pkill -f "bash ./build_vec.sh"
  pgrep -f "build_allV.sh|build_vec.sh| \./c\.sh K4D10G\.V\.V|setup/K4D10G_V_V" >/dev/null || break; sleep 1; done
cd $G/../lean && NEED=1000 SETUP=1 KGN=1 ./cK.sh $1 > /tmp/K4D10/devc.out 2>&1
rg -v "^gate|linter|Hint|Omit it|^$|\[apply\]" /tmp/K4D10/devc.out | rg -B2 -A${3:-16} "error|rc=" | head -${2:-60}
[ -f $G/NORESUME ] || (cd $G && setsid nohup ./build_allV.sh >> logs/buildV.log 2>&1 < /dev/null &) > /dev/null 2>&1
