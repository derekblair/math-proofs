#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 || $# == 2 ]]
input=$(realpath "$1")
cache=
[[ $# != 2 ]] || cache=$(realpath "$2")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in direct early; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
if [[ -n "$cache" ]]; then
 for x in residual.txt profiles.txt owners.txt caps.txt rows.txt; do ln -s "$cache/$x" "$D/$x"; done
else
 for x in coverage owners caps rows; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
 "$D/coverage" "$input" >"$D/residual.txt"
 "$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
 "$D/caps" "$D/profiles.txt" "$input" >"$D/caps.txt"
 "$D/rows" "$D/profiles.txt" "$D/owners.txt" >"$D/rows.txt"
fi
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/FROZEN.sha256")
test='disjoint tail additional 620 row count range (1000000,3000000] exact quartets 1222880234 expected 1222880234 masks disjoint 0, cap-eligible misses 0'
"$D/direct" "$D/profiles.txt" "$D/owners.txt" "$D/caps.txt" "$D/rows.txt" 1000000 3000000 | tee "$D/direct.log"
grep -Fx "$test, bitmap word trials 2445743658, first-right profiles 156276" "$D/direct.log"
"$D/early" "$D/profiles.txt" "$D/owners.txt" "$D/caps.txt" "$D/rows.txt" 1000000 3000000 | tee "$D/early.log"
grep -Fx "$test, early witness trials 3888613695, first-right profiles 156276" "$D/early.log"
for x in OppositeArmPair AffineSupport AffineMatching EarlyWitness; do "${LEAN:-lean}" "$x.lean"; done
