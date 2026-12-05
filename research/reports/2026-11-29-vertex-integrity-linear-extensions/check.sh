#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/VertexIntegrityDiagonal.lean" && lake env lean "$dir/VertexIntegrityGoodSamples.lean" && lake env lean "$dir/BalanceFromSwap.lean" && lake env lean "$dir/VertexIntegrityVolumeCore.lean" && lake env lean "$dir/VertexIntegrityJumpMoments.lean" && lake env lean "$dir/VertexIntegrityWeightedOptimum.lean" && lake env lean "$dir/VertexIntegritySignedShuffle.lean" && lake env lean "$dir/SignedCountBoundedMarkers.lean")
for file in vertex-integrity-gap-replay.py vertex-integrity-diagonal-audit.py singular-diagonal-replay.py integrity3-balance-replay.py exact-curve-division-replay.py vi-exact-polynomial-division-audit.py vi-grouped-jump-replay.py vi_jump_histogram_audit.py vertex-integrity-jump-moment-audit.py vi-bivariate-curve-replay.py vi-weighted-optimum-replay.py vi-signed-optimization-replay.py signed-bump-color-euler-replay.py vi-signed-optimal-count-replay.py vi-signed-bounded-marker-replay.py signed-bump-gap-ie-replay.py; do
  python3 "$dir/$file"
done
