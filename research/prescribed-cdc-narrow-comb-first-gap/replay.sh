#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$src/token.cpp" -o token
"$cxx" -O3 -std=c++20 "$src/verify-token.cpp" -o verify
"$cxx" -O3 -std=c++20 "$src/seven-complete.cpp" -o seven
./token 1000000
python3 "$src/validate.py" BASIS.out
./verify BASIS.out | tee verify.log
grep -F 'relative joins 377820, min width 572, small 0' verify.log
./seven | tee seven.log
grep -F '106 periodic 0 no suffix dominance 27' seven.log
"${LEAN:-lean}" "$src/NarrowWitness.lean"
echo 'ONE-REPEAT TOKEN AND FIRST SUFFIX GAP REPLAY COMPLETE'
