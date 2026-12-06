#!/bin/bash
# qFinalv2 (waits on qD5v2): Final (unconditional strongClique_le42_C8free_delta9 = D5 + openCell9_43) + AxFinal after qD5 and qL43. Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "D5 DONE" qD5v2.log && grep -q "L43 DONE" qL43.log; do
  pgrep -f "[q]D5v2.sh" >/dev/null || grep -q "D5 DONE" qD5v2.log || { echo "qD5 gone without D5 DONE $(date)"; exit 1; }
  pgrep -f "[q]L43.sh" >/dev/null || grep -q "L43 DONE" qL43.log || { echo "qL43 gone without L43 DONE $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.Final K4D9F.AxFinal > devk_Final.log 2>&1 && echo "FINAL DONE $(date)"
