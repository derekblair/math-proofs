#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python palette.py
python mixed_nonagon_flank.py
python high_four.py
python c3_band.py
