#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
cd "$lean_root"
for f in IntervalPrimeFilter SelectableFlowMoments IntervalStarHasse IntervalStarConstruction OrderedStarVolume; do
  lake env lean "$report/$f.lean"
done
python3 "$report/serial-flow-replay.py"
python3 "$report/interval-star-filter-replay.py"
python3 "$report/independent-cut-replay.py"
