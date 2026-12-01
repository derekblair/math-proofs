#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
cc -shared -fPIC -O3 -o cycle_large.so cycle_large.c
python3 native_reference.py
python3 wide_control.py
python3 x0_triples.py
python3 x0_lower_focus.py P Q > x0_lower_focus_pq.log
cat x0_lower_focus_pq.log
python3 x0_highq_dynamic.py C
python3 x0_highq_dynamic.py O
python3 x0_highq_lowanchor.py Q
python3 x0_highq_lowanchor.py P
