#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"${CXX:-g++}" -O3 -std=c++20 "$src/carry-audit.cpp" -o "$tmp/carry-audit"
"$tmp/carry-audit"
python3 "$src/carry.py" 2
python3 "$src/carry.py" 3
"${LEAN:-lean}" "$src/WithinTwo.lean"
echo 'EXACT WITHIN-PART CORRIDORS REPLAY COMPLETE'
