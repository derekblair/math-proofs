#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work" regions.json __pycache__' EXIT
python3 -u regions.py
g++ -O3 -std=c++17 map.cpp -o "$work/four"
python3 -u encode4.py | "$work/four" > "$work/map"
diff -u EXPECTED_FOUR.log "$work/map"
tail -3 "$work/map"
python3 -u case4.py "$work/map"
g++ -O3 -std=c++17 solve5.cpp -o "$work/five"
python3 -u encode5.py | "$work/five" > "$work/bowtie"
diff -u EXPECTED_FIVE.log "$work/bowtie"
head -1 "$work/bowtie"
python3 -u check_c3.py
