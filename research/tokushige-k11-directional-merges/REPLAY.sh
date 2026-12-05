#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
p=../tokushige-k11-joint-fibers
python3 "$p/known.py" "$p/conditional-shapes.tsv" "$p/SAFE-NEW.tsv" > "$build/known.log"
{
 node prefix.js
 node scope.js "$p/conditional-shapes.tsv" "$p/SAFE-NEW.tsv" "$build/known.log" "$p/NEW.log"
 python3 independent_scope.py "$build/known.log" "$p/NEW.log"
} | diff -u EXPECTED.log -
