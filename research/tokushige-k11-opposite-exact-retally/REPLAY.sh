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
signed="$PWD/../tokushige-k11-signed-frontier"
third="$PWD/../tokushige-k11-third-conditional-pair"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$j/known.py" "$j/conditional-shapes.tsv" "$j/SAFE-NEW.tsv" > known.log
python3 "$sp/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$sp/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split.log
for x in opposite-exact-scope two-prior-exact-scope; do
  if [[ $x == opposite-exact-scope ]]; then in=OPPOSITE-POSITIVE.tsv; out=OPPOSITE-EXACT-SCOPE.log; else in=TWO-ALL-PINNED.log; out=TWO-EXACT-SCOPE.log; fi
  node "$base/$x.js" "$base/$in" known.log "$c/CLOSURE.tsv" "$d/ledger-0.tsv" "$d/ledger-400.tsv" | diff -u "$base/$out" -
done
python3 "$base/validate.py" "$base" FINAL-REMAINING.tsv split.log "$pol" "$tri" "$first" "$mixed" "$signed" "$third" | diff -u "$base/SCOPE.log" -
node "$base/cross-prefix.js" | diff -u "$base/CROSS-PREFIX.log" -
for f in opposite_prune opposite_literal; do g++ -O3 -std=c++20 "$base/$f.cpp" -o "$f"; done
cp "$base/OPPOSITE-POSITIVE.tsv" .
python3 "$base/opposite_cold.py" | diff -u "$base/OPPOSITE-COLD.log" -
