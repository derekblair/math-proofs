#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in strict phase2 phase2-direct; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/strict" "$input" all >"$D/strict.log"
grep -Fx 'cohort pairs 277351315456 strict-line miss 136911 3-cut relaxed misses 69354 projected groups 8361' "$D/strict.log"
"$D/phase2" "$input" "$D/strict.log" | tee "$D/phase2.log"
grep -Fx 'pairs 1450064511 projected hits 1450064511 full upper-cut fails 0 residual 0' "$D/phase2.log"
"$D/phase2-direct" "$input" "$D/strict.log" | tee "$D/direct.log"
grep -Fx 'cap-free code-pairs 558495 hits 558495 missed 0' "$D/direct.log"
python3 -B verify_one_cross_strict.py
python3 -B verify_v_line_projection.py
"${LEAN:-lean}" ReciprocalBits.lean
"${LEAN:-lean}" VLineProjection.lean
