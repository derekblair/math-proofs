#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for p in low_n0_oo low_n0_on low_n1_oo low_n1_on mixed_octagon_flank mixed_nonagon_flank; do
  echo "==== $p"
  python "$p.py"
done
