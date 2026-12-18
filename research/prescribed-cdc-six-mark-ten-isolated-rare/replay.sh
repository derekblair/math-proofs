#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Fourier.lean
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
python3 hull.py 512 > "$tmp/poly"
cmp "$tmp/poly" POLYGONS.txt
python3 polygon_audit.py POLYGONS.txt
python3 groups.py > "$tmp/groups"
for s in prob prob-audit; do
  "${CXX:-c++}" -O3 -std=c++20 "$s.cpp" -o "$tmp/$s"
  "$tmp/$s" < "$tmp/groups" > "$tmp/$s.log"
done
cmp "$tmp/prob.log" "$tmp/prob-audit.log"
awk '{n[$9]++}END{if(n[8192]!=39 || n[12288]!=1 || NR!=40)exit 1;print "39 projected maxima 1/8 and one 3/16"}' "$tmp/prob.log"
