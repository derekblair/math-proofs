#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT HUP INT TERM
"${LEAN:-lean}" Fourier.lean
python3 hull.py 512 > "$temp/POLYGONS"
cmp POLYGONS.txt "$temp/POLYGONS"
python3 polygon_audit.py POLYGONS.txt
python3 cuts.py
for tool in gaussian audit corners; do "${CXX:-c++}" -O2 -std=c++20 "$tool.cpp" -o "$temp/$tool"; done
for k in 2 3; do
  python3 groups.py "$k" > "$temp/G$k"
  "$temp/gaussian" "$k" < "$temp/G$k" > "$temp/gauss.$k"
  "$temp/audit" "$k" < "$temp/G$k" > "$temp/audit.$k"
  cmp "$temp/gauss.$k" "$temp/audit.$k"
  cmp "RANK$k.txt" "$temp/gauss.$k"
done
printf '0 8 1 7 5 6\n' | "$temp/corners" 3 > "$temp/GEOMETRY"
cmp GEOMETRY.txt "$temp/GEOMETRY"
test "$(grep -c '^HIGH ' "$temp/GEOMETRY")" = 36
test "$(grep '^HIGH ' "$temp/GEOMETRY" | sed 's/^.*| //' | sort -u | wc -l)" = 6
