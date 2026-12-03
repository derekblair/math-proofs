#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 check.cc -o "$tmp/check"
python3 make_input.py 9 > "$tmp/nine.in"
"$tmp/check" < "$tmp/nine.in" > "$tmp/nine.out"
cat "$tmp/nine.out"
test "$(cat "$tmp/nine.out")" = 'range 1 43046721 reps 722943 scale4 718230 scale8 4713 holdouts 0 digest 5468862860123116503'
