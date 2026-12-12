#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for f in both_atomic one_attached one_large_realized nested_both_final; do
  "${CXX:-c++}" -std=c++17 -O3 "$f.cpp" -o "$tmp/$f"
done
[[ "$("$tmp/both_atomic" 13 1023 | tail -n1)" == "total 0 0" ]]
[[ "$("$tmp/one_attached" 13 99 | tail -n1)" == "total 0 0" ]]
[[ "$("$tmp/one_large_realized" | tail -n1)" == "ONE_LARGE_REALIZED_EXACT residual 0" ]]
[[ "$("$tmp/nested_both_final" 13 511 | tail -n1)" == "NESTED_TWO_REALIZED_EXACT 13 511 residual 0" ]]
python3 check2.py
echo FRANKL_S4_EXACT_REPLAY_COMPLETE
