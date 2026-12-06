#!/bin/sh
set -eu
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cat ../prescribed-cdc-four-circuit/states-* > "$d/full.txt"
c++ -std=c++20 -O3 audit_relaxed.cpp -o "$d/independent"
"$d/independent" "$d/full.txt" > "$d/relaxed.log"
cmp "$d/relaxed.log" RELAXED-AUDIT.log
c++ -std=c++20 -O3 relaxed_four.cpp -o "$d/secondary"
"$d/secondary" < "$d/full.txt" > "$d/secondary.log"
cmp "$d/secondary.log" FOUR-RELAXED.log
"$d/secondary" < four_maxima.txt > "$d/compact.log"
cmp "$d/compact.log" FOUR-RELAXED.log
python3 compressed_four.py "$d/full.txt" "$d/refreshed-maxima.txt" > "$d/maxima.log"
cmp "$d/refreshed-maxima.txt" four_maxima.txt
cmp "$d/maxima.log" MAXIMA-PY.log
if [ "${1:-}" = --lean ]; then
  lean SmallCutArithmetic.lean > "$d/scalar.log"
  cmp "$d/scalar.log" SMALL-CUT.LEAN.log
  lake env lean FourMarkNumeric.lean > "$d/numeric.log"
  cmp "$d/numeric.log" NUMERIC-RELAXED-LEAN.log
fi
