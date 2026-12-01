#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 certify_figures.py
python3 premium.py
python3 hex_hazards.py
python3 small.py
python3 saturation.py
python3 sectors.py
python3 rots66.py
