#!/usr/bin/env bash
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cxx=${CXX:-g++}
for f in colour4 pointed5 check5 spectrum44 spectrum45 spectrum55 independent; do
  "$cxx" -O3 -std=c++20 "$src/$f.cpp" -o "$f"
done
./colour4 states.txt labelled.txt transitions.txt recipes.txt
python3 "$src/dirty.py"
python3 "$src/overlap.py" labelled.txt NewPointedData.lean
cmp "$src/PointedData.lean" NewPointedData.lean
"${LEAN:-lean}" "$src/PointedData.lean"
"${LEAN:-lean}" "$src/ExclusiveGate.lean"
./pointed5 states.txt 40000000 18000 | tee producer.log
grep -F 'COMPLETE exact proper5 width<=64 feasible pointed states 0' producer.log
./check5 POINTED.out states.txt
./spectrum44 labelled.txt
python3 "$src/spectrum35.py" POINTED.out
./spectrum45 labelled.txt POINTED.out
./spectrum55 POINTED.out
python3 "$src/independent.py" labelled.txt POINTED.out spectra.txt
./independent spectra.txt
echo 'ALL NARROW BASAL OVERLAPS REPLAY COMPLETE'
