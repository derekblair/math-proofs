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
"${CXX:-g++}" -O3 -std=c++20 inverse.cpp -o "$D/inverse"
if [[ -n "$cache" ]]; then
 for x in residual.txt profiles.txt owners.txt; do ln -s "$cache/$x" "$D/$x"; done
else
 for x in coverage owners; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
 "$D/coverage" "$input" >"$D/residual.txt"
 "$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
fi
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/FROZEN.sha256")
"$D/inverse" "$D/profiles.txt" "$D/owners.txt" | tee "$D/result.log"
diff -u RESULT.txt "$D/result.log"
if [[ -n "$cache" && -f "$cache/rows.txt" ]]; then
 printf '%s  %s\n' 7d324d62c180479e5d19a176734022b48565c25f1cc881076faf4f3c530fbd1c "$cache/rows.txt" | sha256sum -c -
 python3 row_control.py "$D/profiles.txt" "$cache/rows.txt" >"$D/row_control.log"
 diff -u ROWS.txt "$D/row_control.log"
fi
for x in InverseSixteenControl OppositeArmPair DenseInverse TauClosure; do "${LEAN:-lean}" "$x.lean"; done
