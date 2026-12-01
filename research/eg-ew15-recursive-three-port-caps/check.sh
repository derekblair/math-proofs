#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 states.py > "$d/states"
diff -u REPLAY.log "$d/states"
python3 ladder.py > "$d/ladder"
diff -u LADDER.log "$d/ladder"
cat "$d/ladder"
c++ -O3 -std=c++17 base.cpp -o "$d/base"
"$d/base" > "$d/cube"
diff -u cube.log "$d/cube"
tail -n1 "$d/cube"
