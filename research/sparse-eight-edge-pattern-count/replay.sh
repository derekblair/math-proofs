#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT HUP INT TERM
c++ -std=c++17 -O3 labeled-census.cpp -o "$w/labeled"
"$w/labeled" > "$w/labeled.log"
cmp "$w/labeled.log" LABELED-CENSUS.log
python3 ear-census.py ../sparse-short-paths-boat-count/INV.log "$w/labeled.log" > "$w/ear.log"
cmp "$w/ear.log" CENSUS.log
python3 signed-controls.py > "$w/signed.log"
cmp "$w/signed.log" SIGNED.log
echo SPARSE-EIGHT-EDGE-PATTERNS-EXACT-COLD-PASS
