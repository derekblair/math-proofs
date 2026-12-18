#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/URMCliquePorts.lean" && lake env lean "$dir/URMBridgeVerifier.lean" && lake env lean "$dir/URMWeightedSelector.lean" && lake env lean "$dir/URMHubThreshold.lean" && lake env lean "$dir/URMExpressionWeights.lean")
export PYTHONDONTWRITEBYTECODE=1
for file in port-grammar-replay.py urm-clique-width-replay.py weighted-urm-clique-replay.py weighted-urm-clique-fallback-replay.py weighted-urm-strict-weight-check.py weighted_urm_clique_width_replay.py weighted-linear-expression-replay.py urm-rank-hub-sparsifier-audit.py urm-hub-euler-fixed-matching.py urm-role-gaussian-audit.py; do
  python3 "$dir/$file"
done

for script in urm-weight-one-matching-hardness-replay.js urm-expression-additive-roles-replay.js urm-weight-boundary-strict-three-color-replay.js; do
  node "$dir/$script"
done
