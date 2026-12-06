#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
j="$PWD/../tokushige-k11-joint-fibers"
c="$PWD/../tokushige-k11-balanced-coarsening"
g="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
sp="$PWD/../tokushige-k11-split-transfers"
pol="$PWD/../tokushige-k11-correlated-phase-pools"
tri="$PWD/../tokushige-k11-correlated-triples"
first="$PWD/../tokushige-k11-two-pair-conditional"
mixed="$PWD/../tokushige-k11-pair-and-signed-extension"
sg="$PWD/../tokushige-k11-signed-frontier"
third="$PWD/../tokushige-k11-third-conditional-pair"
opp="$PWD/../tokushige-k11-opposite-exact-retally"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$sp/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split.log
node "$base/cross-exact-scope.js" "$base/CROSS-POSITIVE.tsv" known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | cut -f1-9 | diff -u "$base/CROSS-SCOPE.log" -
python3 "$base/validate.py" "$base" FINAL-REMAINING.tsv split.log "$pol" "$tri" "$first" "$mixed" "$sg" "$third" "$opp" | diff -u "$base/SCOPE.log" -
for f in cross cross_literal; do g++ -std=c++20 -O3 "$base/$f.cpp" -o "$f"; done
cp "$base/CROSS-POSITIVE.tsv" .
python3 "$base/cross_cold.py" | diff -u "$base/CROSS-COLD.log" -
