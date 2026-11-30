#!/usr/bin/env bash
set -euo pipefail
d=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$d"
sha256sum -c SOURCE.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base="${RESEARCH_BASE:-$d/..}/eg-signed-girth-five"
(cd "$base"; sha256sum -c SOURCE.sha256; python3 assemble.py "$work/base.lean")
cat IMPORTS.lean "$work/base.lean" IntrinsicPacking.lean SparseHexC8.lean > "$work/full.lean"
printf '%s  %s\n' 849c52c8c2a9ac7afeab5348f1cb03e5a5f73ad5ddb4ce8851459babf4b1cfa2 "$work/full.lean" | sha256sum -c -
"${LEAN:-lean}" -j1 --stdin < "$work/full.lean"
"${LEAN:-lean}" -j1 --stdin < HeptagonSeparatedTriple.lean
"${LEAN:-lean}" -j1 --stdin < SparseHexThirtyArithmetic.lean
node verify-dodeca-chain.js
node verify-pent-hept.js
