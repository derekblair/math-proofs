#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(
  cd "$repo"
  for file in JumpPreorderGlue JumpPairLift JumpCountingLift HasseTwoProfiles JumpCliqueExtrema; do
    lake env lean "$dir/$file.lean"
  done
)
export PYTHONDONTWRITEBYTECODE=1
for script in jump-dp-replay.py jump-hasse-witness-replay.py jump_has_tw_eth_c6_replay.py jump-signed-selection-replay.py jump_required_subsets_signed_replay.py directed_hasse_profile_replay.py jump-clique-extrema-replay.py; do
  python3 "$dir/$script"
done
