#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
c="$PWD/../tokushige-k11-balanced-coarsening"
g="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
s="$PWD/../tokushige-k11-split-transfers"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$s/residual.py" "$c/REMAINING.tsv" "$g/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" >/dev/null
python3 "$s/scope.py" "$c/CLOSURE.tsv" FINAL-REMAINING.tsv > split-scope.log
python3 "$base/validate_scope.py" FINAL-REMAINING.tsv split-scope.log "$base/ONE-POSITIVE.tsv" "$base/PAIR-POSITIVE.tsv"
g++ -std=c++20 -O3 "$base/prefix_one.cpp" -o prefix-one
./prefix-one | diff -u "$base/PREFIX-ONE.tsv" -
for f in one one_literal pair pair_literal; do g++ -std=c++20 -O3 "$base/$f.cpp" -o "$f"; done
cp "$base/ONE-POSITIVE.tsv" POSITIVE.tsv
python3 "$base/cold_one.py" | diff -u "$base/ONE-COLD.log" -
cp "$base/PAIR-POSITIVE.tsv" POSITIVE.tsv
python3 "$base/cold_pair.py" | diff -u "$base/PAIR-COLD.log" -
