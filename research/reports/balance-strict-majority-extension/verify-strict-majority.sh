#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
out="${1:?new output directory required}"
mkdir -- "$out"
out="$(cd -- "$out" && pwd)"
export TMPDIR="$out"
${CXX:-c++} -O3 -std=c++17 "$here/scout.cpp" -o "$out/scout"
${CXX:-c++} -O3 -std=c++17 "$here/exact-padding.cpp" -lgmpxx -lgmp -o "$out/exact-padding"
${CXX:-c++} -O3 -std=c++17 "$here/base-margins.cpp" -lgmpxx -lgmp -o "$out/base-margins"
"$out/scout" > "$out/ranks.txt"
"$out/exact-padding" < "$out/ranks.txt"
python3 "$here/verify-thresholds.py" "$out/ranks.txt"
"$out/base-margins" 1464 7 605 1400
