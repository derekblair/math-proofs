#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 || $# == 2 ]]
input=$(realpath "$1")
proof=
[[ $# != 2 ]] || proof=$(realpath "$2")
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in coverage owners caps domain encode trim_jj_rup; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
"$D/coverage" "$input" >"$D/residual.txt"
"$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
"$D/caps" "$D/profiles.txt" "$input" >"$D/caps.txt"
"$D/domain" "$D/profiles.txt" "$D/owners.txt" 0 "$D/domain.txt"
"$D/encode" "$D/profiles.txt" "$D/caps.txt" "$D/shard.cnf" "$D/selectors.txt" 2 "$D/domain.txt"
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/FROZEN.sha256")
if [[ -n "$proof" ]]; then
 printf '%s  %s\n' e8fa17884ee7061522c84849193adf921936bf51ec8e66463c43683bd1774462 "$proof" | sha256sum -c -
 gzip -cd "$proof" >"$D/proof.bin"
else
 status=0
 "${CADICAL:-cadical}" --unsat --lrat "$D/shard.cnf" "$D/proof.bin" || status=$?
 [[ $status == 20 ]]
fi
"$D/trim_jj_rup" "$D/shard.cnf" "$D/proof.bin" "$D/trim.cnf" "$D/trim.lrat"
if [[ -n "$proof" ]]; then (cd "$D"; sha256sum -c "$recipe/PROOF.sha256"); fi
"${LEAN:-lean}" --run CheckShardLRAT.lean "$D/trim.cnf" "$D/trim.lrat"
for x in AffineSupport AffineMatching OppositeArmPair Dominance; do "${LEAN:-lean}" "$x.lean"; done
