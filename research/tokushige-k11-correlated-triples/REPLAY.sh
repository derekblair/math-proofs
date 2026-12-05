#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
c="$PWD/../tokushige-k11-balanced-coarsening"
g="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
s="$PWD/../tokushige-k11-split-transfers"
prev="$PWD/../tokushige-k11-correlated-phase-pools"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
python3 "$base/validate_scope.py" "$base" FINAL-REMAINING.tsv split-scope.log "$prev" | diff -u "$base/SCOPE.log" -
node "$base/phase_asymmetry.js" | diff -u "$base/PHASE-ASYMMETRY-COLD.log" -
node "$base/short_groups.js" | diff -u "$base/SHORT-GROUPS-COLD.log" -
for f in pair pair_literal; do g++ -std=c++20 -O3 "$prev/$f.cpp" -o "$f"; done
for f in triple triple_literal; do g++ -std=c++20 -O3 "$base/$f.cpp" -o "$f"; done
cp "$base/POSITIVE.tsv" POSITIVE.tsv
cp "$base/TRIPLE-ALL.tsv" TRIPLE-POSITIVE.tsv
python3 "$prev/cold_pair.py" | diff -u "$base/PAIR-NEXT-COLD.log" -
python3 "$base/cold_triple.py" | diff -u "$base/TRIPLE-ALL-COLD.log" -
