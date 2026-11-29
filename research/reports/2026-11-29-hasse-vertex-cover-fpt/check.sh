#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
work="$(mktemp -d)"
trap 'rm -rf -- "${work}"' EXIT
cd -- "$lean_root"
lake env lean --root="$report" -o "$work/LeonStarUnisolvence.olean" "$report/LeonStarUnisolvence.lean"
lean_path="$work:$(lake env printenv LEAN_PATH)"
for f in VertexCoverGap VertexCoverFPTTarget VertexCoverMoments ConcreteStarForms HasseGapReconstruction TypeWordLabeling CoMoMSupportDescent CoMoMDuality CoMoMExactLoop ExactPerturbation GeneralizedVandermonde; do
  lake env env LEAN_PATH="$lean_path" lean --root="$report" "$report/$f.lean"
done
python3 "$report/le-vertex-cover-fpt.py"
python3 "$report/le-aomoto-check.py"
