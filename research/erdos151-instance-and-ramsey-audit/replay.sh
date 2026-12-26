#!/bin/sh
set -eu
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for source in control replace replace3 explore; do
  c++ -std=c++20 -O3 "$source.cpp" -o "$d/$source"
done
"$d/control"
python3 extension.py
python3 switch.py
"$d/replace" < rows.txt
"$d/replace3" < rows.txt
"$d/explore" < rows.txt
