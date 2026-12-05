#!/bin/bash
# auto61b2 (devk exit status; head -40 hid rc line in v1): finish the (6,1) W61 tail after the B3 split (S3_0..6, B3, Cell) via devk.sh; appends CHAIN61 DONE to auto61.log
# on success so the existing qD7/qD6 waiters (relaunched) proceed. Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
for m in K4D9W61.S3_1 K4D9W61.S3_2 K4D9W61.S3_3 K4D9W61.S3_4 K4D9W61.S3_5 K4D9W61.S3_6 K4D9W61.B3 K4D9W61.Cell; do
  out=$(RESUME=1 ./devk.sh $m 2>&1); st=$?; hw=$(echo "$out" | grep VmHWM | tail -1)
  if [ $st -eq 0 ]; then echo "$(date +%H:%M:%S) rc=0 $m $hw" | tee -a auto61.log
  else echo "$out" | grep -v warning | grep -A8 error | head -40; echo "$(date +%H:%M:%S) STOP at $m (auto61b) $hw" | tee -a auto61.log; exit 1; fi
done
echo "$(date +%H:%M:%S) CHAIN61 DONE (auto61b: W61 tail after B3 split)" | tee -a auto61.log
