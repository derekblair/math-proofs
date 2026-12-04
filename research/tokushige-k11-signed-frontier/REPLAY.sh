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
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
python3 "$base/validate.py" "$base" FINAL-REMAINING.tsv split-scope.log "$old" "$tri" "$prev" "$mixed" | diff -u "$base/SCOPE.log" -
node "$tri/short_groups.js" | diff -u "$tri/SHORT-GROUPS-COLD.log" -
for f in signed signed_literal; do g++ -O3 -std=c++20 "$mixed/$f.cpp" -o "$f"; done
python3 "$mixed/cold_signed.py" "$base/POSITIVE.tsv" | diff -u "$base/COLD.log" -
