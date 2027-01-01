#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
node "$report/hasse-vertex-cover-jump-profile-replay.js"
node "$report/hasse-vertex-cover-signed-bump-replay.js"
python3 "$report/exact-weight-hardness.py"

python3 "$report/exact-weight-eth.py"
