#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 verify.py
python3 positive.py
python3 triples.py > "$temp/virtual.in"
c++ -O3 -std=c++20 cutcheck.cpp -o "$temp/cutcheck"
"$temp/cutcheck" < "$temp/virtual.in"
