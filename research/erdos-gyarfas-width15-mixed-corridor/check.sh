#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O3 exact.cpp -o "$d/exact"
"$d/exact" > "$d/out"
diff -u REPLAY.log "$d/out"
awk '{ a+=$2;b+=$3;c+=$4; if($4) print } END { if(NR!=162||a!=3258||b!=16||c!=9) exit 1 }' "$d/out"
