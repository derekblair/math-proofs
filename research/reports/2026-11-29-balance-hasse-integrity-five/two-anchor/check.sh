#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 vi5_two_anchor_export.py
g++ -O3 -std=c++17 vi5_two_anchor_census.cpp -o census
./census < vi5_two_anchor_data0.txt
./census < vi5_two_anchor_data1.txt
python3 vi5_two_anchor_gap_replay.py
