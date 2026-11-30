#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in coverage mixed; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/coverage" "$input" >"$D/residual.txt" 2>"$D/coverage.log"
cat "$D/coverage.log"
grep -Fx 'exact cap-free subset witnesses, pairs 13636125 proved 12883086 other 753039 distinct 747105' "$D/coverage.log"
[[ $(wc -l <"$D/residual.txt") == 747105 ]]
"$D/mixed" "$input" "$D/residual.txt" | tee "$D/mixed.log"
grep -Fx 'mixed placed leaves test rows 747105, normals 132300, colour selections 25033694, candidate words 19690201787, misses 0' "$D/mixed.log"
python3 -B audit_opposite_disjoint.py
"${LEAN:-lean}" OppositeArmPair.lean
