#!/bin/sh
set -eu
cd "$(dirname "$0")"
cc -shared -fPIC -O3 -o cycle_fast.so cycle_fast.c
python3 native_reference.py
python3 support7_caps.py
python3 support7_geom.py
