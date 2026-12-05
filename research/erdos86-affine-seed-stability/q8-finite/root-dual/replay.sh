#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
tmp="$(mktemp -d)"; trap 'rm -rf -- "$tmp"' EXIT
python3 certify.py --price > "$tmp/price.in"
flags=(-O3 -std=c++17)
if command -v grep >/dev/null && test -f /proc/cpuinfo && grep -qw bmi2 /proc/cpuinfo; then flags+=(-mbmi2); fi
g++ "${flags[@]}" max_price.cpp -o "$tmp/max_price"
"$tmp/max_price" < "$tmp/price.in" | tee "$tmp/max.log"
python3 certify.py "$tmp/max.log"
