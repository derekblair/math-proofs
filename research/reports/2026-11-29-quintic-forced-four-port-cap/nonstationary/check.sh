#!/usr/bin/env bash
set -euo pipefail
src="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LC_ALL=C
python3 "$src/low-count-automata-independent.py"
for mode in five three; do
  python3 "$src/quintic-shared-$mode-isolate-export.py"
done
"${CXX:-g++}" -O3 -std=c++17 "$src/quintic-nonstationary.cpp" -o check-fixed
a="$(./check-fixed 10 <quintic-shared-five-isolate.txt)"
b="$(./check-fixed 8 <quintic-shared-three-isolate.txt)"
echo "$a"; echo "$b"
[[ "$a" == '343 graphs, 76 matrices, max F 12 max B 3 neutral graph nodes 1718 arcs 0 no cycle' ]]
[[ "$b" == '4 graphs, 4 matrices, max F 7 max B 3 neutral graph nodes 50 arcs 0 no cycle' ]]
if [[ "${1:-}" == '--full' ]]; then
  for mode in five three; do
    python3 "$src/quintic-shared-$mode-all-export.py"
  done
  [[ $(wc -l <quintic-shared-five-all.txt) == 3220 ]]
  [[ $(wc -l <quintic-shared-three-all.txt) == 40 ]]
  "${CXX:-g++}" -O3 -std=c++17 "$src/quintic-batch-dump.cpp" -o dump-matrices
  ./dump-matrices 10 <quintic-shared-five-all.txt >quintic-shared-five-matrices.txt
  [[ $(wc -l <quintic-shared-five-matrices.txt) == 372 ]]
  "${CXX:-g++}" -O3 -std=c++17 "$src/quintic-transfer-dump.cpp" -o quintic-transfer-dump
  c="$(python3 "$src/quintic-multiple-five.py")"
  printf '%s\n' "$c"
  [[ "$c" == $'qualified matrix cell types 399\nsupports 9 6\nno cycle 38 0' ]]
fi
