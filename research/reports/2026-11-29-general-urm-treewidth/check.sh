#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/URMThresholdCompression.lean" && lake env lean "$dir/URMRankRefinement.lean")
export PYTHONDONTWRITEBYTECODE=1
for file in urm-treewidth-replay.py urm-kruskal-compression-audit.py urm-boundary-dp-audit.py; do
  python3 "$dir/$file"
done
