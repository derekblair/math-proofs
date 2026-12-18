#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(cd "$repo" && lake env lean "$dir/URMThresholdCompression.lean" && lake env lean "$dir/URMRankRefinement.lean" && lake env lean "$dir/URMSignedRank.lean")
olean_dir="$(mktemp -d)"
trap 'rm -rf "$olean_dir"' EXIT
(
  cd "$repo"
  lake env bash -c '
    set -euo pipefail
    export LEAN_PATH="$1:$LEAN_PATH"
    for file in URMCohort URMBridgeVerifier URMRankCertificate; do
      lean --root="$2" -o "$1/$file.olean" "$2/$file.lean"
    done
    lean --root="$2" "$2/URMRankExistence.lean"
  ' _ "$olean_dir" "$dir"
)
export PYTHONDONTWRITEBYTECODE=1
for file in urm-treewidth-replay.py urm-kruskal-compression-audit.py urm-boundary-dp-audit.py urm-signed-count-replay.py urm-signed-euler-audit.py urm-signed-join-tiny.py; do
  python3 "$dir/$file"
done
