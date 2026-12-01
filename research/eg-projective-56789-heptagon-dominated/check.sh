#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python verify_palette.py
python low_n0_2b_o.py
python fan.py
python slots.py
