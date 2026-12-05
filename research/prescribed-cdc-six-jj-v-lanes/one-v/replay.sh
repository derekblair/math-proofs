#!/usr/bin/env bash
set -euo pipefail
[[ $# == 1 ]]
input=$(realpath "$1")
cd "$(dirname "$0")"
D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT
for x in main direct; do
  "${CXX:-g++}" -O3 -std=c++20 "$x.cpp" -o "$D/$x"
  "$D/$x" "$input" | tee "$D/$x.log"
  for pair in '0 1' '0 2' '1 2' '2 3'; do
    n=6923844
    [[ "$pair" != 0* ]] || n=3189987
    grep -Fx "DONE $pair upper cuts $n misses 0" "$D/$x.log"
  done
done
"${LEAN:-lean}" Dominance.lean
