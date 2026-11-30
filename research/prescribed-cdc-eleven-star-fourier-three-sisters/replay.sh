#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Fourier.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 hull.py 128 > "$tmp/polygons"
cmp "$tmp/polygons" POLYGONS.txt
python3 polygon_audit.py POLYGONS.txt
python3 groups.py > "$tmp/groups"
for source in run audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$source.cpp" -o "$tmp/$source"
done
cd "$tmp"
PAIR_HALF=1 ALL_SCORES=1 ./run groups 0 3 > result
PAIR_HALF=1 ALL_SCORES=1 ./audit groups 0 3 > independent
sed '$d' result > A
sed '$d' independent > B
cmp A B
grep -q '^passed 40/40 max 1179648 den 3145728' result
grep -q '^passed 40/40 max 1179648 den 3145728' independent
tail -1 result
