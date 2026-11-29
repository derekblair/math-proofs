#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 weights.py | cmp - WEIGHTS.log
python3 chart.py | cmp - CHART.log
for c in fast a6-zero a6-orbits fast-zero; do "${CXX:-g++}" -O3 -std=c++20 "$c.cpp" -o "$c"; done
out=$(mktemp -d)
mkdir -p "$out"/{a6-orbit-patterns,a6-patterns,split-patterns}
export out
seq 0 7 | xargs -P "${JOBS:-4}" -I '{}' sh -ec './a6-orbits "$1" 8 < A6.txt >"$out/a6-orbit-patterns/$1.log"' sh '{}'
seq 0 7 | xargs -P "${JOBS:-4}" -I '{}' sh -ec './a6-zero "$1" 8 < A6.txt >"$out/a6-patterns/$1.log"' sh '{}'
seq 0 29 | xargs -P "${JOBS:-4}" -I '{}' sh -ec './fast-zero canonical "$1" < MIX.txt >"$out/split-patterns/$1.log"' sh '{}'
./fast canonical < MIX.txt > "$out/FAST-MIX.log"
for d in a6-orbit-patterns a6-patterns split-patterns; do diff -r "$out/$d" "$d"; done
cmp "$out/FAST-MIX.log" FAST-MIX.log
python3 audit.py
