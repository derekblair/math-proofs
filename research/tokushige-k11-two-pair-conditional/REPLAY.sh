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
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
node "$base/independent-literal.js" | diff -u "$base/INDEPENDENT-COLD.log" -
node "$base/scope-two.js" "$base/FIRST-TWO.log" | diff -u "$base/FIRST-TWO-SCOPE.log" -
python3 "$base/compare_prefix.py" "$base"
python3 "$base/validate_scope.py" "$base" FINAL-REMAINING.tsv split-scope.log "$old" "$tri" | diff -u "$base/SCOPE.log" -
for f in twopair twopair_literal; do g++ -O3 -std=c++20 "$base/$f.cpp" -o "$f"; done
cp "$base/FIRST-TWO.log" .
python3 "$base/cold_two.py" | diff -u "$base/FIRST-TWO-COLD.log" -
