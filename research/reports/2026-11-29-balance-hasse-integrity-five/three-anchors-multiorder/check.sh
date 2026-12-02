#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp ./*.py ./*.cpp "$out"
cd "$out"
python3 anchor-profile-majority-cases.py
python3 width-check.py
g++ -O3 -std=c++17 multiorient-exact.cpp -o census
for i in 0 1 2 3; do
  ./census "majority-$i.txt"
  test ! -s "majority-$i.txt.remaining"
done
