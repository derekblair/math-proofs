#!/usr/bin/env bash
set -euo pipefail
[[ $# -ge 1 && $# -le 3 ]]
input=$(realpath "$1")
proof=; cache=
if [[ $# -ge 2 && $2 != - ]]; then proof=$(realpath "$2"); fi
if [[ $# -eq 3 ]]; then cache=$(realpath "$3"); fi
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
printf '%s  %s\n' 93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3 "$input" | sha256sum -c -
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in domain encode trim_jj_rup; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
if [[ -n "$cache" ]]; then
 for x in residual profiles owners caps; do ln -s "$cache/$x.txt" "$D/$x.txt"; done
else
 for x in coverage owners caps; do "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"; done
 "$D/coverage" "$input" >"$D/residual.txt"
 "$D/owners" "$input" "$D/residual.txt" "$D/profiles.txt" "$D/owners.txt"
 "$D/caps" "$D/profiles.txt" "$input" >"$D/caps.txt"
fi
"$D/domain" "$D/profiles.txt" "$D/owners.txt" 130 "$D/domain.txt"
recipe=$PWD
(cd "$D"; sha256sum -c "$recipe/INPUT.sha256")
"$D/encode" "$D/profiles.txt" "$D/caps.txt" "$D/shard.cnf" "$D/selectors.txt" 0 "$D/domain.txt"
(cd "$D"; sha256sum -c "$recipe/CNF.sha256")
if [[ -n "$proof" ]]; then
 printf '%s  %s\n' 19df1fd4e5bb42120876c745d0597d1347590512e749d97026c265afc9626b40 "$proof" | sha256sum -c -
 gzip -cd "$proof" >"$D/proof.bin"
else
 status=0
 "${CADICAL:-cadical}" --unsat --lrat "$D/shard.cnf" "$D/proof.bin" || status=$?
 [[ $status == 20 ]]
fi
"$D/trim_jj_rup" "$D/shard.cnf" "$D/proof.bin" "$D/trim.cnf" "$D/trim.lrat"
if [[ -n "$proof" ]]; then (cd "$D"; sha256sum -c "$recipe/PROOF.sha256"); fi
"${LEAN:-lean}" --run CheckShardLRAT.lean "$D/trim.cnf" "$D/trim.lrat"
for x in AffineSupport AffineMatching; do "${LEAN:-lean}" "$x.lean"; done
