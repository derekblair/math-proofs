#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 certify_figures.py
python3 premium.py
python3 hex_premium.py
python3 edge_signatures.py
python3 saturation.py
python3 rots66.py
