#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -std=c++20 -O3 "$src/projection5.cpp" -o "$tmp/projection"
"$tmp/projection"
python3 "$src/audit6.py"
"${LEAN:-lean}" "$src/SixFactors.lean"
echo 'SIX FULL-FIVE FACTORS REPLAY COMPLETE'
