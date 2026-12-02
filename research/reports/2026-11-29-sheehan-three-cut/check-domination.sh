#!/usr/bin/env bash
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$1" && pwd)"
(
  cd "$repo"
  for file in SheehanDominationObstacle SheehanEightPathDom SheehanHarrisDegree16Constants; do
    lake env lean "$dir/$file.lean"
  done
)
export PYTHONDONTWRITEBYTECODE=1
for script in sheehan-stable-dom-all-orders.py sheehan-stable-dom-even-odd-factors.py sheehan-internal-path-domination.py sheehan-weak-block-replay.py sheehan_harris_degree16_exact.py; do
  python3 "$dir/$script"
done
