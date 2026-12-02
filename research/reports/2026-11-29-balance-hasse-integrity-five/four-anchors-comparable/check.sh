#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 forms.py > forms.in
python3 vol.py
g++ -std=c++20 -O3 scan.cpp -o scan
g++ -std=c++20 -O3 fallback.cpp -o fallback
./scan < forms.in > scan.out
./fallback < forms.in > fallback.out
python3 verify.py
python3 dp-check.py
