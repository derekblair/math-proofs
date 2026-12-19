#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cd "$lean_root"
lean_path="$work:$(lake env printenv LEAN_PATH)"
for f in IntervalPrimeFilter SelectableFlowMoments IntervalStarHasse IntervalStarConstruction OrderedStarVolume SerialFlowConservation IntervalStarOracleSize IntervalFactorClique FiniteFieldQuadrature; do
  lake env env LEAN_PATH="$lean_path" lean --root="$report" -o "$work/$f.olean" "$report/$f.lean"
done
python3 "$report/serial-flow-replay.py"
python3 "$report/interval-star-filter-replay.py"
python3 "$report/independent-cut-replay.py"
python3 "$report/interval-factor-membership-replay.py"
python3 "$report/hasse-forest-quadrature-replay.py"
