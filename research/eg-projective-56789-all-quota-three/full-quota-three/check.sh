#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for s in noo_adj_mix nn_adj_mix nooisolated_n nn_adj_mix_last cross_nn_o cross_nn_n; do
  echo "==== $s"
  python "$s.py"
done
