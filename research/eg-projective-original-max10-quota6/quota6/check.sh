#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
python3 native_reference.py
python3 x0_triples.py
python3 x0_lower_focus.py P Q > x0_lower_focus_pq.log
cat x0_lower_focus_pq.log
python3 x0_q_more_p0.py 6
python3 x0_q_more_no_p0_focused.py 6
python3 x0_all_big_unmarked.py
