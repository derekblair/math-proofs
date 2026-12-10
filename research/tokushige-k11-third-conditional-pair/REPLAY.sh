#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
c="$PWD/../tokushige-k11-balanced-coarsening"
g="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
s="$PWD/../tokushige-k11-split-transfers"
old="$PWD/../tokushige-k11-correlated-phase-pools"
tri="$PWD/../tokushige-k11-correlated-triples"
prev="$PWD/../tokushige-k11-two-pair-conditional"
mixed="$PWD/../tokushige-k11-pair-and-signed-extension"
sign="$PWD/../tokushige-k11-signed-frontier"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
node "$base/generic-independent.js" "$base/THIRD-TWO.log" | diff -u "$base/THIRD-TWO-INDEP.log" -
node "$prev/scope-two.js" "$base/THIRD-TWO.log" | diff -u "$base/THIRD-TWO-SCOPE.log" -
python3 "$base/validate.py" "$base" FINAL-REMAINING.tsv split-scope.log "$old" "$tri" "$prev" "$mixed" "$sign" | diff -u "$base/SCOPE.log" -
for f in twopair twopair_literal; do g++ -O3 -std=c++20 "$prev/$f.cpp" -o "$f"; done
cp "$base/THIRD-TWO.log" FIRST-TWO.log
python3 "$prev/cold_two.py" | diff -u "$base/THIRD-TWO-COLD.log" -
