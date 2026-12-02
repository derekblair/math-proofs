#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 arcs.py > "$d/cases"
diff -u CASES25.txt "$d/cases"
python3 inventory.py > "$d/inv"
diff -u INVENTORY.log "$d/inv"
python3 labelcontrol.py > "$d/labels"
diff -u LABEL.log "$d/labels"
python3 dominance.py > "$d/dom"
diff -u DOMINANCE.log "$d/dom"
${CXX:-g++} -std=c++17 -O3 cap.cpp -o "$d/cap"
for n in 11 13 15 17 19 21 23 25; do
 for m in 0 1; do
  echo "section $n $m"
  timeout 240 "$d/cap" "$n" "$m" 0 < "$d/cases"
 done
done > "$d/res"
diff -u EXPECTED.log "$d/res"
cat "$d/inv" "$d/labels" "$d/dom"
