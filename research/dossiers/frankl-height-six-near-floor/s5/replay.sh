#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for f in both_atomic one_attached one_large_lambda1 nested_both_lambda1_joint; do
  "${CXX:-c++}" -std=c++17 -O3 "$f.cpp" -o "$tmp/$f"
done
[[ "$("$tmp/both_atomic" 13 1023 | tail -n1)" == "total 0 0" ]]
[[ "$("$tmp/one_attached" 13 99 | tail -n1)" == "total 0 0" ]]
[[ "$("$tmp/one_large_lambda1" | tail -n1)" == "ONE_LARGE_REALIZED_EXACT residual 0" ]]
[[ "$("$tmp/nested_both_lambda1_joint" 13 511 | tail -n1)" == "NESTED_TWO_REALIZED_EXACT 13 511 residual 0" ]]
[[ "$(python3 scout_s5.py)" == $'0 0 []\n1 0 []' ]]
echo FRANKL_S5_EXACT_REPLAY_COMPLETE
