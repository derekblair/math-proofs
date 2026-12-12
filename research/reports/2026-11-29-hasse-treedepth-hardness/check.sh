#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
cd "$lean_root"
lean_path="$work:$(lake env printenv LEAN_PATH)"
for f in TreedepthCompressionCount TreedepthCompressionForest TreedepthActualGadget TreedepthPosetHeight TreedepthActualHeight TreedepthGadgetSize TreedepthPrimeQueries PrimeStickMultinomial TreedepthPrimeExistence TreedepthColorPlans TreedepthBandObstructions; do
  lake env env LEAN_PATH="$lean_path" lean --root="$report" -o "$work/$f.olean" "$report/$f.lean"
done
python3 "$report/treedepth-forest-replay.py"
python3 "$report/treedepth-prime-replay.py"
