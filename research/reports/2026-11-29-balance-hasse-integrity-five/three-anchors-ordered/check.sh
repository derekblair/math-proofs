#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 ordered-anchor-kernel.py
g++ -std=c++20 -O3 ordered-anchors-exact.cpp -o scan
./scan
test ! -s ordered-anchors-remaining.log
python3 ordered-anchors-event-audit.py
