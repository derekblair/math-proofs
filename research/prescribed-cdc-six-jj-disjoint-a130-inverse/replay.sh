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
for x in domain anchors inverse; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
if [[ -n "$cache" ]]; then
 for x in residual.txt profiles.txt owners.txt; do ln -s "$cache/$x" "$D/$x"; done
else
 for x in coverage owners; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
 "$D/coverage" "$input" >"$D/residual.txt"
 "$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
fi
"$D/domain" "$D/profiles.txt" "$D/owners.txt" 130 "$D/domain.txt"
"$D/anchors" "$D/profiles.txt" "$D/domain.txt" "$D/anchor.bin" | tee "$D/anchors.log"
grep -Fx 'A16 anchored rank-six head 130 ACD 188430529 bases 300 type pairs 313710, proofs with multiplicity 529840402, solves 89346632 residual 99083897' "$D/anchors.log"
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/FROZEN.sha256")
"$D/inverse" "$D/profiles.txt" "$D/domain.txt" "$D/anchor.bin" | tee "$D/result.log"
grep -Fx 'A16 anchored+inverse 130 ACD 188430529 solver-independent literal controls 51200, postrank 99083897, exact full 99081230, |bad|<16 2586, support or B-domain exclusion 81, remaining 0' "$D/result.log"
for x in AnchoredQuotient InverseSixteenControl OppositeArmPair; do "${LEAN:-lean}" "$x.lean"; done
