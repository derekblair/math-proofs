#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
cd "$lean_root"
lake env lean "$report/TreedepthCompressionCount.lean"
lake env lean "$report/TreedepthCompressionForest.lean"
python3 "$report/treedepth-forest-replay.py"
python3 "$report/treedepth-prime-replay.py"
