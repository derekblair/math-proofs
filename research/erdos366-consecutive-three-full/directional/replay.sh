#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
CXX=${CXX:-g++}
LEAN=${LEAN:-lean}
"$CXX" -O3 -std=c++20 -Wall -Wextra -fopenmp directional.cpp -lgmpxx -lgmp -o "$D/sweep366"
"$CXX" -O3 -std=c++20 -fopenmp control_classifier.cpp -lgmpxx -lgmp -o "$D/controls"
"$D/controls" > "$D/classifier-raw.log"
python3 -B control.py
OMP_NUM_THREADS=4 "$D/sweep366" 10000000 reverse | tee "$D/reverse"
grep -q '^HIT(reversed) 8 9$' "$D/reverse"
grep -q '^HIT(reversed) 12167 12168$' "$D/reverse"
grep -q ' hits=2$' "$D/reverse"
"$LEAN" -j1 Residual.lean
if [[ ${FULL:-0} == 1 ]]; then
  OMP_NUM_THREADS=${OMP_NUM_THREADS:-8} "$D/sweep366" 100000000000000000000000000 | tee "$D/target"
  diff -u <(grep '^ceiling_on_3full=' global-directional-26.log) <(grep '^ceiling_on_3full=' "$D/target")
fi
