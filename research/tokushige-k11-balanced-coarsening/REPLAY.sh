#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
base="$PWD"
p=../tokushige-k11-joint-fibers
q=../tokushige-k11-directional-merges
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
python3 "$p/known.py" "$p/conditional-shapes.tsv" "$p/SAFE-NEW.tsv" > "$build/known.log"
cp "$p/NEW.log" "$q/EXPECTED.log" "$build/"
cd "$build"
python3 "$base/independent_closure.py" known.log NEW.log EXPECTED.log | diff -u "$base/EXPECTED-CLOSURE.log" -
cmp CLOSURE.tsv "$base/CLOSURE.tsv"
cmp REMAINING.tsv "$base/REMAINING.tsv"
