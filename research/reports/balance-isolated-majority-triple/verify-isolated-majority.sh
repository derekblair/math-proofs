#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -f "$work/exact" "$work/output"; rmdir "$work"' EXIT
"${CXX:-g++}" -std=c++17 -O3 isolated-majority.cpp -lgmpxx -lgmp -o "$work/exact"
"$work/exact" 1464 7 605 1400 emit > "$work/output"
grep -Fx 'type order: (0,-1) (2,-1) (3,-1) (4,-1) (0,0) (1,0) (2,0) (3,0) (4,0) (0,1) (1,1) (2,1) (4,1)' "$work/output"
python3 isolated-majority-rank.py "$work/output"
