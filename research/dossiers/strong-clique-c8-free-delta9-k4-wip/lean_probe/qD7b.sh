#!/bin/bash
# qD7b: D7b (le42_of_cells2_43_52 = D7 + openCell9_34; 2 hyps) + AxD7b after qPipe_v3 (PIPE DONE: C34fin, B7 built). Native, Neon review pending.
cd /workspace/research/STRC6/k4d9/lean_probe
until grep -q "PIPE DONE" ../nu3/q34/qPipe_v3.log; do
  pgrep -f "[q]Pipe_v3.sh" >/dev/null || grep -q "PIPE DONE" ../nu3/q34/qPipe_v3.log || { echo "qPipe_v3 gone without PIPE DONE $(date)"; exit 1; }
  sleep 60; done
./devk_full.sh K4D9F.D7b K4D9F.AxD7b > devk_D7b.log 2>&1 && echo "D7b DONE $(date)"
