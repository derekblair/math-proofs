#!/usr/bin/env bash
set -euo pipefail
d=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$d"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
base="${RESEARCH_BASE:-$d/..}/eg-signed-girth-five"
sparse="${SPARSE_HEX_BASE:-$d/..}/eg-sparse-hex-intrinsic"
(cd "$base"; sha256sum -c SOURCE.sha256; python3 assemble.py "$w/base.lean")
(cd "$sparse"; sha256sum -c SOURCE.sha256; cat IMPORTS.lean "$w/base.lean" IntrinsicPacking.lean SparseHexC8.lean > "$w/sparse.lean")
printf '%s  %s\n' 849c52c8c2a9ac7afeab5348f1cb03e5a5f73ad5ddb4ce8851459babf4b1cfa2 "$w/sparse.lean" | sha256sum -c -
cat "$w/sparse.lean" HeptagonGeometry.lean ThirtyDeficitEndpoint.lean > "$w/full.lean"
printf '%s  %s\n' 4783fbf3be557ce161c01b78fde33a5fb9984a60664294e7290c8ce3d25408ed "$w/full.lean" | sha256sum -c -
node verify-two-ear-barrier.js
"${LEAN:-lean}" -j1 --stdin < "$w/full.lean"
