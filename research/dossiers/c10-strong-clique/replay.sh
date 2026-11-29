#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for p in paired_skeleton10 reference10 completions10; do
  "${CXX:-c++}" -std=c++17 -O3 "$here/$p.cpp" -o "$p"
done
./paired_skeleton10 10 20 > scaffolds.log
./reference10 > reference.log
cmp scaffolds.log reference.log
cat reference.log
for k in 7 8; do
  ./paired_skeleton10 "$k" 20 emit | sed -n "s/^G /$k /p" | ./completions10 "$k" > "charts$k.txt" 2> "charts$k.log"
  tail -1 "charts$k.log"
done
python3 "$here/check_stocks.py"
python3 "$here/verify_hairy7.py"
python3 "$here/check_cap10_cover.py"
node "$here/check_cap9_exceptions.js" cap9-roster.txt
node "$here/check_cap9_cover.js"
node "$here/check_cap9_dense.js"
