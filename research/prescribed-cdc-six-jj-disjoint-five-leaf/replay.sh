#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
"${CXX:-g++}" -O3 -std=c++20 check.cpp -o "$D/control"
"$D/control" "$input" "$D/literal.txt" | tee "$D/log"
grep -Fx 'literal min16 105 canonical with a min16 stencil 2840 / 3257' "$D/log"
grep -Fx 'exact disjoint no-cut joins 121550625 misses 0' "$D/log"
python3 -B independent.py "$D/literal.txt"
"${LEAN:-lean}" OppositeArmPair.lean
