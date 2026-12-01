#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
c++ -std=c++17 -O3 small.cpp -o "$d/s"
c++ -std=c++17 -O3 extended.cpp -o "$d/e"
"$d/s" > "$d/s.log"
diff -u REPLAY.log "$d/s.log"
python3 crossing.py > "$d/c.log"
python3 geodesics.py > "$d/g.log"
diff -u GEODESICS.log "$d/g.log"
diff -u CROSSING.log "$d/c.log"
"$d/e" 10 12 > "$d/e.log"
diff -u EXTENDED.log "$d/e.log"
cat "$d/e.log"
