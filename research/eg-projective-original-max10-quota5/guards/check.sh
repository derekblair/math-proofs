#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 t2_bounded_original.py
python3 quadrilateral_corner.py
python3 arithmetic.py
python3 b2_x0.py
python3 x0_no_h4.py
