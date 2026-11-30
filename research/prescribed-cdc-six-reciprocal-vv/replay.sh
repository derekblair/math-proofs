#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
catalogue=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$catalogue" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
"${CXX:-g++}" -O3 -std=c++20 strict.cpp -o "$D/strict"
"${CXX:-g++}" -O3 -std=c++20 fallback.cpp -o "$D/fallback"
 "${CXX:-g++}" -O3 -std=c++20 phase2.cpp -o "$D/phase2"
 "${CXX:-g++}" -O3 -std=c++20 phase2-direct.cpp -o "$D/phase2-direct"
"$D/strict" "$catalogue" all >"$D/strict.log"
grep -Fx 'cohort pairs 188706835216 strict-line miss 304314 3-cut relaxed misses 124596 projected groups 11064' "$D/strict.log"
 "$D/phase2" "$catalogue" "$D/strict.log" | tee "$D/phase2.log"
grep -Fx 'pairs 1280091276 projected hits 1280091276 full upper-cut fails 0 residual 0' "$D/phase2.log"
 "$D/phase2-direct" "$catalogue" "$D/strict.log"
"$D/fallback" "$catalogue" "$D/a" "$D/b" | tee "$D/fallback.log"
grep -Fx 'one strict-line-miss cohort: compatible upper cut pairs 504 / exact physical colour matches 504 / one-V-line projection 504' "$D/fallback.log"
python3 independent.py "$D/a" "$D/b"
"${LEAN:-lean}" ReciprocalBits.lean
"${LEAN:-lean}" VLineProjection.lean
