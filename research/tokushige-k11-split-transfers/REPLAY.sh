#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
p="$PWD/../tokushige-k11-balanced-coarsening"
q="$PWD/../tokushige-k11-size-two-three-mergers"
d="$PWD/../tokushige-k11-double-singleton"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "$build"
python3 "$base/residual.py" "$p/REMAINING.tsv" "$q/GROUP23-SCOPE.log" "$d/ledger-0.tsv" "$d/ledger-400.tsv" > "$build/residual.log"
python3 "$base/scope.py" "$p/CLOSURE.tsv" FINAL-REMAINING.tsv | diff -u "$base/EXPECTED-SCOPE.log" -
if [[ "${1:-}" == "--seeds" ]]; then
  node "$base/move.js" 2 | diff -u "$base/EXPECTED-ONE.log" -
  node "$base/move23.js" | diff -u "$base/EXPECTED-TWO-THREE.log" -
fi
