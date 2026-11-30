#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in coverage owners caps rows direct early; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/coverage" "$input" >"$D/residual.txt"
"$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
"$D/caps" "$D/profiles.txt" "$input" >"$D/caps.txt"
"$D/rows" "$D/profiles.txt" "$D/owners.txt" >"$D/rows.txt"
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/FROZEN.sha256")
test='small isolated tapes 670 threshold 1000000 exact quartets 158412880 expected 158412880 31-cap eligible 158412880 masks disjoint 0'
"$D/direct" "$D/profiles.txt" "$D/owners.txt" "$D/caps.txt" "$D/rows.txt" 1000000 | tee "$D/direct.log"
grep -Fx "$test" "$D/direct.log"
"$D/early" "$D/profiles.txt" "$D/owners.txt" "$D/caps.txt" "$D/rows.txt" 1000000 | tee "$D/early.log"
grep -Fx "$test, early witness trials 409863639" "$D/early.log"
for x in OppositeArmPair AffineSupport AffineMatching Dominance EarlyWitness; do "${LEAN:-lean}" "$x.lean"; done
