#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -std=c++20 -O3 abelscout.cpp -o "$work/a"
c++ -std=c++20 -O3 abelcross.cpp -o "$work/b"
"$work/a" > "$work/a.txt"
"$work/b" > "$work/b.txt"
grep '^possible ' "$work/a.txt" | sort > "$work/p"
grep '^possible ' "$work/b.txt" | sort > "$work/q"
cmp "$work/p" "$work/q"
python3 verifyabel.py "$work/p"
