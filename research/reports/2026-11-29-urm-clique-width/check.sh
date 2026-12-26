#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
out=$(mktemp -d "${TMPDIR:-/tmp}/urm.XXXXXXXX")
echo "Fresh Lean outputs in $out"
(cd "$repo" && lake env bash -eu -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  mkdir -p "$2/MathProofs/URMTreewidth"
  for m in Basic Kotzig; do
    path="MathProofs/URMTreewidth/$m"
    lean --trust=0 -DwarningAsError=true -j2 -R . -o "$2/$path.olean" "$path.lean"
  done
  for m in URMCliquePorts URMPortEncoding URMBridgeVerifier URMWeightedSelector URMHubThreshold URMExpressionWeights URMTerm URMRun URMRestriction URMTransitions URMEvaluator URMBipartite URMHistogram URMGraph URMRecords URMSentence URMFinite URMKotzig URMAccept URMActive URMCompiler URMBridgeQuery URMLinks URMEndpoints URMCensus URMDecorate URMValidate URMStreamCount URMDraw Audit; do
    lean --trust=0 -DwarningAsError=true -j2 -R "$1" -o "$2/$m.olean" "$1/$m.lean"
  done
  export LEAN_PATH="$(lean --print-prefix)/lib/lean:$LEAN_PATH"
  for m in Basic Kotzig; do leanchecker -v "MathProofs.URMTreewidth.$m"; done
  for m in URMCliquePorts URMPortEncoding URMBridgeVerifier URMWeightedSelector URMHubThreshold URMExpressionWeights URMTerm URMRun URMRestriction URMTransitions URMEvaluator URMBipartite URMHistogram URMGraph URMRecords URMSentence URMFinite URMKotzig URMAccept URMActive URMCompiler URMBridgeQuery URMLinks URMEndpoints URMCensus URMDecorate URMValidate URMStreamCount URMDraw Audit; do
    leanchecker -v "$m"
  done
' bash "$dir" "$out")
export PYTHONDONTWRITEBYTECODE=1
for file in hub-compressed-forest-reference.py port-grammar-replay.py urm-clique-width-replay.py weighted-urm-clique-replay.py weighted-urm-clique-fallback-replay.py weighted-urm-strict-weight-check.py weighted_urm_clique_width_replay.py weighted-linear-expression-replay.py urm-rank-hub-sparsifier-audit.py urm-hub-euler-fixed-matching.py urm-role-gaussian-audit.py; do
  python3 "$dir/$file"
done

for script in urm-weight-one-matching-hardness-replay.js urm-expression-additive-roles-replay.js urm-weight-boundary-strict-three-color-replay.js; do
  node "$dir/$script"
done
