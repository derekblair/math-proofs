#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(
  cd "$repo"
  lake env lean "$dir/IdealPadMDS.lean"
  lake env lean "$dir/IdealPadEntropyConverse.lean"
  lake env lean "$dir/IdealPadErrorThreshold.lean"
)
python3 "$dir/ideal_mobile_pad_bandwidth_replay.py"
python3 "$dir/adaptive-tier-replay.py"

python3 "$dir/correlated-frontier-replay.py"
python3 "$dir/ideal_pad_correlation_replay.py"

python3 "$dir/public-errors-replay.py"
