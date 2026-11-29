#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
lean_root="${1:-$report/../../../lean}"
work="$(mktemp -d)"
trap 'rm -rf -- "${work}"' EXIT
cd -- "$lean_root"
lean_path="$work:$(lake env printenv LEAN_PATH)"
for f in VertexCoverGap VertexCoverFPTTarget VertexCoverMoments LeonStarUnisolvence ConcreteStarForms HasseGapReconstruction TypeWordLabeling CoMoMSupportDescent CoMoMDuality CoMoMExactLoop ExactPerturbation GeneralizedVandermonde CoMoMRestrictionPolynomial CoMoMContraction ConcreteStarDualKernel GapWords HasseSuffixCover CoMoMSectorMatrix CoMoMSectorIndices GapWordCoefficients CoMoMLocalSupport CoMoMDualMatrixKernel GapTupleCoefficients CoMoMGlobalKernel CoMoMIndexAdapter CoMoMGenericMinors CoMoMSquareSystem JumpMoments ExactBumpScore CoMoMParameterDegree CoMoMCoefficientGrowth CoMoMActualStep CoMoMActualLoop CoMoMRecursiveEvaluator CoMoMRecursiveGeneric HasseFixedCoreCount ModularMarkerOrder ModularJumpExchange ModularPrefix ModularRankPolynomial; do
  lake env env LEAN_PATH="$lean_path" lean --root="$report" -o "$work/$f.olean" "$report/$f.lean"
done
python3 "$report/le-vertex-cover-fpt.py"
python3 "$report/le-aomoto-check.py"

python3 "$report/modular-quotient-markers.py"
python3 "$report/modular-jump-replay.py"
python3 "$report/modular-pair-count.py"
