#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for t in minima search; do "${CXX:-g++}" -O3 -std=c++20 "$t.cpp" -o "$D/$t"; done
"$D/minima" "$input" 1 >"$D/minima.txt"
[[ $(wc -l <"$D/minima.txt") == 24505 ]]
"$D/search" "$D/minima.txt" | tee "$D/result.log"
grep -Fx 'pair-sum 64-bit three-cut tests 13452765246 misses 0' "$D/result.log"
if [[ ${BRUTE:-0} == 1 ]]; then
  "${CXX:-g++}" -O3 -std=c++20 search-unbucketed.cpp -o "$D/brute"
  "$D/brute" "$D/minima.txt" | tee "$D/brute.log"
  grep -Fx 'pair-sum 64-bit three-cut tests 13452765246 misses 0' "$D/brute.log"
fi
python3 -B audit_opposite_pair.py
"${LEAN:-lean}" OppositeArmPair.lean
"${LEAN:-lean}" Dominance.lean
