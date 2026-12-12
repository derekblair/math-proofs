#!/bin/sh
set -eu
cat1=$(realpath "${1:-r39-32-e104.g6}")
cat2=$(realpath "${2:-r36-17.g6}")
a=$(sha256sum "$cat1")
b=$(sha256sum "$cat2")
[ "${a%% *}" = feb5bd789012d9657246d235d3181db3bf607933085bf462ce05cd9703d15eef ]
[ "${b%% *}" = 3286c5366ddc70f349c3f7e798d7acbc79dc026c7abe0c8f406cad41ca990361 ]
src=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$cat1" "$work/r39-32-e104.g6"
cp "$cat2" "$work/r36-17.g6"
cp "$src/positive16.py" "$work/"
cd "$work"
for s in core17 core17cross; do
 c++ -O3 -std=c++20 "$src/$s.cpp" -o "$work/$s"
 "$work/$s" > "$work/$s.log"
 cmp "$src/$s.log" "$work/$s.log"
 tail -2 "$work/$s.log"
done
python3 -B positive16.py
