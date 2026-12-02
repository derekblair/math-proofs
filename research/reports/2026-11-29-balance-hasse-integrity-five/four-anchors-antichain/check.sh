#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 quantize-anchor-volume.py
python3 antichain-four-anchor-volume-audit.py
g++ -std=c++20 -O3 antichain-four-anchor-probe.cpp -o scan
./scan > antichain-four-anchor-verified.log
grep -Fx 'pairs checked 61484407, no certified anchor witness 250' antichain-four-anchor-verified.log
python3 antichain-four-anchor-fallback.py
