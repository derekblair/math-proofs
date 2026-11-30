#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -O3 -std=c++20 proj4.cpp -o "$tmp/proj4"
"$tmp/proj4" | tee "$tmp/proof"
grep -F 'dirty>=3 4 min 24 periodic 1' "$tmp/proof"
python3 proj3.py
"${LEAN:-lean}" CleaningGate.lean
echo 'NARROW CLEANING SIZE GATES REPLAY COMPLETE'
