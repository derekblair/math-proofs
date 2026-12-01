#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
python3 native_reference.py
python3 x0_triples.py
python3 x0_lower_focus.py P > x0_lower_focus_pq.log
cat x0_lower_focus_pq.log
python3 x0_q5_no_p0.py
python3 x0_q5_p0.py
