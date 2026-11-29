#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/Integrity4TwoAnchorHighFull.lean" && lake env lean "$dir/ThreeAnchorGapBalance.lean")
for script in balance4-one-anchor-replay.py balance4-two-anchor-replay.py balance4-three-anchor-replay.py; do
  python3 "$dir/$script"
done
