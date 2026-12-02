#!/bin/bash
# Like devc.sh but for a list of modules (file of names or args): pause build_allV once, compile each module via c.sh
# (memacct gate inside), skipping up-to-date oleans; log to logs/devm.log; stop at the first failure; resume build_allV.
# native, Neon review pending.
G=/workspace/research/STRC6/k4d10/gen43cert
for i in $(seq 1 600); do
  pkill -f "bash ./build_allV.sh"; pkill -f "bash ./build_vec.sh"
  pgrep -f "build_allV.sh|build_vec.sh| \./c\.sh K4D10G\.V\.V|setup/K4D10G_V_V" >/dev/null || break; sleep 1; done
L=$G/../lean; cd $L
if [ -f "$1" ]; then MODS=$(cat $1); else MODS="$@"; fi
rc=0
for m in $MODS; do
  f=${m//.//}; [ /tmp/K4D10/olean/$f.olean -nt src/$f.lean ] && continue
  o=$(NEED=1000 SETUP=1 ./c.sh $m 2>&1); r=$(echo "$o" | rg "VmHWM|rc=" | tr '\n' ' ')
  echo "$(date +%H:%M:%S) $r" >> $G/logs/devm.log
  echo "$r" | rg -q "rc=0" || { echo "$o" | rg -v "warning|linter" | tail -25 >> $G/logs/devm.log; echo "FAILED $m" >> $G/logs/devm.log; rc=1; break; }
done
echo "DEVM_DONE rc=$rc $(date +%H:%M:%S)" >> $G/logs/devm.log
[ -f $G/NORESUME ] || (cd $G && setsid nohup ./build_allV.sh >> logs/buildV.log 2>&1 < /dev/null &) > /dev/null 2>&1
