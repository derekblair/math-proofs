#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp *.py *.cpp "$t"
cd "$t"
python alt_three.py >alt3.log
python wheel6_regions.py
python alt_combine_any_fast.py
g++ -O3 -std=c++17 h3_fast.cpp -o wheel
python h3_wheel_any_orbit.py | ./wheel > final.log
! grep -q BAD final.log
test "$(tail -1 final.log)" = '95508 370812 0'
cat final.log
