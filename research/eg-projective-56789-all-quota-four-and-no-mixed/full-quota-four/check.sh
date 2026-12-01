#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for p in block3_reverse low_BB n1_low_consecutive hidden_b_high low_pairs low_four_all; do
 echo "==== $p"
 python "$p.py"
done
