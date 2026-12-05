#!/bin/bash
# qD5v2 (waits on qPipe_v3): D5 (le42_of_cells1_43 = D6 + openCell9_34) + AxD5 after qD6v2 (D6 DONE) and qPipe_v3 (PIPE DONE: C34fin built). Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "D6 DONE" qD6v2.log && grep -q "PIPE DONE" ../nu3/q34/qPipe_v3.log; do
  pgrep -f "[q]D6v2.sh" >/dev/null || grep -q "D6 DONE" qD6v2.log || { echo "qD6v2 gone without D6 DONE $(date)"; exit 1; }
  pgrep -f "[q]Pipe_v3.sh" >/dev/null || grep -q "PIPE DONE" ../nu3/q34/qPipe_v3.log || { echo "qPipe_v3 gone without PIPE DONE $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.D5 K4D9F.AxD5 > devk_D5.log 2>&1 && echo "D5 DONE $(date)"
