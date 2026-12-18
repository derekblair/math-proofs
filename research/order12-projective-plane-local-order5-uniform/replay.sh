#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for c in scan independently pairs uniform_independent; do
  "${CXX:-c++}" -O3 -std=c++17 "$c.cpp" -o "$d/$c"
done
python3 starters.py > "$d/order5"
"$d/scan" < "$d/order5" > "$d/ORDER5.log"
"$d/independently" < "$d/order5" > "$d/ORDER5-INDEPENDENT.log"
diff -u ORDER5.log "$d/ORDER5.log"
diff -u ORDER5.log "$d/ORDER5-INDEPENDENT.log"
python3 uniform.py "$d/pairs" > "$d/UNIFORM.log"
python3 direct_input.py > "$d/uniform"
"$d/uniform_independent" < "$d/uniform" > "$d/UNIFORM-INDEPENDENT.log"
diff -u UNIFORM.log "$d/UNIFORM.log"
diff -u UNIFORM-INDEPENDENT.log "$d/UNIFORM-INDEPENDENT.log"
"${LEAN:-lean}" Shapes.lean > "$d/LEAN.log"
diff -u LEAN.log "$d/LEAN.log"
