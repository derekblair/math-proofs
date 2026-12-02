#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O3 exact.cpp -o "$d/exact"
"$d/exact" > "$d/out"
diff -u REPLAY.log "$d/out"
awk '{ a+=$2;b+=$3;c+=$4; n+=($4!=0) } END { if(NR!=768||a!=97359||b!=122||c!=67||n!=51) exit 1 }' "$d/out"
python3 transitions.py
