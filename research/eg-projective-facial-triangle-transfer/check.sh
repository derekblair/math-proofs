#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 t2_next.py
python3 quadrilateral_corner.py
