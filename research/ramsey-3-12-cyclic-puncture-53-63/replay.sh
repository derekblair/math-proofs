#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
c++ -O3 -std=c++20 enumerate.cpp -o "$work/primary"
c++ -O3 -std=c++20 crosscheck.cpp -o "$work/cross"
"$work/primary" > "$work/primary.log"
"$work/cross" > "$work/cross.log"
cat "$work/primary.log" "$work/cross.log"
grep '^mask ' "$work/primary.log" | sort > "$work/one"
grep '^mask ' "$work/cross.log" | sort > "$work/two"
cmp "$work/one" "$work/two"
python3 verify.py "$work/primary.log"
python3 verify.py "$work/cross.log"
