#!/bin/bash
# After build_allV reaches 261/261: compile chainC (J36, NC16-26, V/All, E15/E16 glue, Close7*, Close8) via devm.sh,
# then Cell43.Main and Cell43.Axioms43 via devcK.sh (KGen oleans). Logs to logs/final43.log. native, Neon review pending.
G=/workspace/research/STRC6/k4d10/gen43cert; cd $G
while :; do n=$(ls /tmp/K4D10/olean/K4D10G/V/*/Main.olean 2>/dev/null | wc -l); [ "$n" -ge 261 ] && ! pgrep -f "bash ./build_allV.sh" >/dev/null && break; sleep 60; done
echo "V done $(date +%H:%M:%S)" >> logs/final43.log
./devm.sh $G/jobs/chainC.txt; tail -1 logs/devm.log >> logs/final43.log
tail -1 logs/devm.log | rg -q "rc=0" || { echo "STOP chainC" >> logs/final43.log; exit 1; }
for m in K4D10G.Cell43.Main K4D10G.Cell43.Axioms43; do
  touch NORESUME; ./devcK.sh $m 80 >> logs/final43.log 2>&1; cp /tmp/K4D10/devc.out logs/final43_$m.out; rm -f NORESUME
  rg -q "rc=0" logs/final43_$m.out || { echo "STOP $m" >> logs/final43.log; exit 1; }
done
echo "FINAL43_DONE $(date +%H:%M:%S)" >> logs/final43.log
