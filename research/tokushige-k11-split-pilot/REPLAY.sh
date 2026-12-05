#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
g++ -std=c++20 -O3 prefix.cpp -o "$w/prefix"
g++ -std=c++20 -O3 split.cpp -o "$w/split"
for i in 0 1 2 3; do "$w/prefix" TAIL-ROSTER.tsv "$i" 4 | diff -u "AUGMENTED-$i.log" -; done
for i in 0 1 2; do python3 split-driver.py "$i" "$w/split" | diff -u "SPLIT-$i.log" -; done
python3 verify.py | diff -u VERIFIED.log -
if [ "$#" -gt 0 ] && [ "$1" = '--all-tail' ]; then
    g++ -std=c++20 -O3 tail.cpp -o "$w/tail"
    python3 verify-tails.py "$w/tail"
fi
