#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/VertexIntegrityDiagonal.lean")
for file in vertex-integrity-gap-replay.py vertex-integrity-diagonal-audit.py singular-diagonal-replay.py; do
  python3 "$dir/$file"
done
