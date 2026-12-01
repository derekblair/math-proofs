#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O3 exact.cpp -o "$d/exact"
"$d/exact" > "$d/corridor"
diff -u REPLAY.log "$d/corridor"
PYTHONDONTWRITEBYTECODE=1 python3 transitions.py
PYTHONDONTWRITEBYTECODE=1 python3 check_pairs.py > "$d/cycles"
diff -u CYCLES.log "$d/cycles"
tail -3 "$d/cycles"
