#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 verify.py > "$d/verify.log"
cmp VERIFY.log "$d/verify.log"
"${LEAN:-lean}" -j1 Witness.lean > "$d/lean.log"
cmp LEAN.log "$d/lean.log"
"${CXX:-c++}" -std=c++20 -O3 classify.cpp -o "$d/classify"
for i in 0 1 2 3 4; do "$d/classify" "$i"; done > "$d/classify.log"
cmp CLASSIFY.log "$d/classify.log"
python3 independent.py > "$d/independent.log"
cmp INDEPENDENT.log "$d/independent.log"
cat "$d/verify.log" "$d/lean.log" "$d/classify.log" "$d/independent.log" 
