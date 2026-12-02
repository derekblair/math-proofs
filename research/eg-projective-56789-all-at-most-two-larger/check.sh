#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python palette.py
python mixed_nonagon_flank.py
python high_four.py
python c3_band.py
python high_three_and_oct.py
python high_two_and_two_oct.py
python c3_band_oct.py
python mixed_isolated_n1_single.py
python mixed_isolated_n1_double.py
python mixed_isolated_n0.py
