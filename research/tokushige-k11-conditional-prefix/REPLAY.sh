#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cxx="${CXX:-g++}"
"$cxx" -std=c++20 -O3 -Wall -Wextra conditional-prefix34.cpp -o "$tmp/prefix"
"$cxx" -std=c++20 -O3 -Wall -Wextra exact-joint34-fast.cpp -o "$tmp/tail"
for i in {0..3}; do
    "$tmp/prefix" conditional-shapes.tsv "$i" 4 >"$tmp/CONDITIONAL-$i.log"
    "$tmp/prefix" conditional-shapes.tsv "$i" 4 baseline >"$tmp/BASELINE-$i.log"
    cmp "$tmp/CONDITIONAL-$i.log" "CONDITIONAL-$i.log"
    cmp "$tmp/BASELINE-$i.log" "BASELINE-$i.log"
done
python3 independent-prefix.py
python3 replay-tail.py "$tmp/tail" "$@"
