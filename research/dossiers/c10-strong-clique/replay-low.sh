#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for p in paired_skeleton10 completions10; do
  "${CXX:-c++}" -std=c++17 -O3 "$here/$p.cpp" -o "$p"
done
./paired_skeleton10 6 4 | tee stage.log
grep -Fx 'stage 6 0 0' stage.log >/dev/null
for k in 3 4 5; do
  ./paired_skeleton10 "$k" 4 emit | sed -n "s/^G /$k /p" | ./completions10 "$k" 4 > "charts$k.txt" 2> "charts$k.log"
done
python3 -B "$here/exact_low10.py"
