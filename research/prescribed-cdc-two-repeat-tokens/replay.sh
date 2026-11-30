#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 "$src/token.cpp" -o produce
"$cxx" -O3 -std=c++20 "$src/verify.cpp" -o verify
./produce 1000000
python3 "$src/validate.py" BASIS.out
./verify BASIS.out | tee verify.log
grep -F 'relative joins 33155055, least certified partial width 513, small 0' verify.log
"${LEAN:-lean}" "$src/TwoToken.lean"
echo 'TWO-REPEAT TOKEN FLOW THEOREM REPLAY COMPLETE'
