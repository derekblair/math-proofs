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
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
node "$base/independent-next.js" | diff -u "$base/INDEPENDENT-NEXT.log" -
node "$prev/scope-two.js" "$base/TWO-INPUT.log" | cut -f1-8 | diff -u <(cut -f1-8 "$base/TWO-SCOPE.log") -
python3 "$base/scope.py" "$base" FINAL-REMAINING.tsv split-scope.log "$old" "$tri" "$prev" | diff -u "$base/NEW-SCOPE.log" -
for f in twopair twopair_literal; do g++ -O3 -std=c++20 "$prev/$f.cpp" -o "$f"; done
cp "$base/TWO-INPUT.log" FIRST-TWO.log
python3 "$prev/cold_two.py" | diff -u "$base/TWO-COLD.log" -
node "$tri/short_groups.js" | diff -u "$tri/SHORT-GROUPS-COLD.log" -
for f in signed signed_literal; do g++ -O3 -std=c++20 "$base/$f.cpp" -o "$f"; done
python3 "$base/cold_signed.py" "$base/SIGNED-INPUT.tsv" | diff -u "$base/SIGNED-COLD.log" -
