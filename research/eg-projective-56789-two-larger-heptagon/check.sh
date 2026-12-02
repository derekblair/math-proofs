#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cp *.py regions.json fast.cpp "$t"
cd "$t"
cp regions.json expected-regions.json
python verify_palette.py
python regions.py
cmp regions.json expected-regions.json
g++ -std=c++17 -O3 fast.cpp -o verify-wheel
for c in 4 5; do
  CENTER=$c python encode.py | ./verify-wheel > "p$c"
  cat "p$c"
  case "$c" in 4) expect='16 107377 0';; 5) expect='56315 9350444 0';; esac
  test "$(tail -1 "p$c")" = "$expect"
  ! grep -q BAD "p$c"
done
python double.py
python alternate.py
python b2exception.py
python b2large.py
