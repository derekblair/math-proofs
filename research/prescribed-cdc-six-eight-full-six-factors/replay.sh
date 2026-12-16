#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
"$cxx" -std=c++20 -O3 "$src/projection6.cpp" -o projection
"$cxx" -std=c++20 -O3 "$src/audit6-closure.cpp" -o certificate
./projection
./certificate
python3 "$src/audit.py"
"${LEAN:-lean}" "$src/EightFactors.lean"
echo 'EIGHT FULL-SIX FACTORS REPLAY COMPLETE'
