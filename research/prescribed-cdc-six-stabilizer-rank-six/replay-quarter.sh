#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
python orbits.py | diff -u ORBITS.txt -
g++ -std=c++20 -O3 -march=native quarter_generic.cpp -o "$temp"/quarter_generic
grep -v '^#' ORBITS.txt | while read -r a b c d e x y z orbit; do
 echo "CASE $a $b $c $d $e $x $y $z orbit $orbit"
 "$temp"/quarter_generic "$a" "$b" "$c" "$d" "$e" "$x" "$y" "$z" 2>&1
done | diff -u QUARTER-ALL.log -
