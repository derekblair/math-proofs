#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for s in nn_bhigh_next n0_bn_osingle n0_bnn_singlehigh n0_bmixed_n3 n3_bnn_bo low_ono mix_n0_lowN mix_n1_lowN; do
 echo "==== $s"
 python "$s.py"
done
