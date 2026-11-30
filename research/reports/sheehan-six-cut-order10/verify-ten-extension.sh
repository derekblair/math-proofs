#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
common="$here/../sheehan-six-cut"
out="${1:?new output directory required}"
mkdir -- "$out"
out="$(cd -- "$out" && pwd)"
export TMPDIR="$out"
${CXX:-c++} -O3 -std=c++20 "$common/six-shore.cpp" -o "$out/shore"
${CXX:-c++} -O3 -std=c++20 "$common/join.cpp" -o "$out/join"
for n in 6 7 10; do
  "$out/shore" "$n" 0 100000000 > "$out/profiles-$n.txt" 2> "$out/status-$n.txt"
done
for k in 6 7; do
  "$out/join" "$out/profiles-$k.txt" "$out/profiles-10.txt" 100000000 > "$out/join-$k-10.txt"
done
python3 -B "$here/audit-ten-extension.py" "$out"
