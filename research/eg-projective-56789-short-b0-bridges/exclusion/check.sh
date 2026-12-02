#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 bridge1_two_arcs.py
python3 bridge2_flank.py
python3 bridge2_optimized.py
