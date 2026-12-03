#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
"${CXX:-c++}" -O3 -std=c++17 check.cc -o "$tmp/check"
python3 make_input.py 12 > "$tmp/twelve.in"
"$tmp/check" < "$tmp/twelve.in" > "$tmp/twelve.out"
cat "$tmp/twelve.out"
test "$(cat "$tmp/twelve.out")" = 'range 1 43046721 reps 602152 scale4 575741 scale8 26411 holdouts 0 digest 17646714451973671497'
