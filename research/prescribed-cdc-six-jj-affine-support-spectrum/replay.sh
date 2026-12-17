#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c INPUTS.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in spectrum pair; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/spectrum" "$input" >"$D/spectra.txt"
"$D/pair" "$D/spectra.txt" | tee "$D/result.log"
grep -Fx 'classes 0 0 relabeled 4496818 codes 266266 1542704 0 0 0 0 124668 2563180' "$D/result.log"
grep -Fx 'classes 0 1 relabeled 6884558 codes 382803 1892026 0 0 0 0 193179 4416550' "$D/result.log"
grep -Fx 'classes 1 0 relabeled 7711150 codes 529737 2345766 0 0 0 0 221542 4614105' "$D/result.log"
grep -Fx 'classes 1 1 relabeled 11805650 codes 771457 3024154 0 0 0 0 337995 7672044' "$D/result.log"
python3 -B independent.py
for x in AffineSupport AffineMatching OrbitSpectrum OppositeArmPair; do "${LEAN:-lean}" "$x.lean"; done
