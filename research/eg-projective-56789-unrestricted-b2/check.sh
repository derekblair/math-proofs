#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp *.py *.cpp "$t"
cd "$t"
export PYTHONDONTWRITEBYTECODE=1
python b2_regions.py >regions.log
test "$(tail -1 regions.log)" = 'total 48'
echo 'B2 capped patterns: 48'
g++ -O3 -std=c++17 b2_fast.cpp -o b2
python b2_unrestricted.py | ./b2 > exact.log
test "$(tail -1 exact.log)" = '1425081 853567998 0'
! grep -q BAD exact.log
cat exact.log
