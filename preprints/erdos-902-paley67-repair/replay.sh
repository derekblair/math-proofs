#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 cover_bound_extended.py > "$d/COVER.log"
cmp COVER-EXACT.log "$d/COVER.log"
g++ -std=c++20 -O3 forced_star_exact_fast.cc -o "$d/terminal"
"$d/terminal" 20 550000 > "$d/STAR.log"
cmp STAR20-FAST.log "$d/STAR.log"
test "$(grep -c '^inside .*capped 0 witness 0$' "$d/STAR.log")" -eq 19
echo "Exact replay verified: 19 forced repair seeds closed at budget 20."
