#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
python3 native_reference.py
python3 x0_triples.py
python3 x0_quota_four.py
