#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$src/carry4.cpp" -o producer
"$cxx" -O3 -std=c++20 "$src/direct-audit.cpp" -o audit
for mode in 22 31; do
  ./producer "$mode" | tee "P$mode.log"
  ./audit "$mode" | tee "A$mode.log"
  cmp "P$mode.log" "A$mode.log"
done
"${LEAN:-lean}" "$src/FourPart.lean"
echo 'EXACT FOUR-LABEL CORRIDORS REPLAY COMPLETE'
