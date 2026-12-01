#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python probe_n3_mixed_b.py
python probe_mixed_bhigh_h.py
python probe_n0_mixed_b_singlehigh.py
