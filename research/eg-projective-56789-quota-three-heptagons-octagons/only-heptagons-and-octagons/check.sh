#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python n0_p1_o_probe.py
python probe_q3_o_low_gap.py
python probe_q3_o_adj.py
python probe_q3_o_adj_last.py
