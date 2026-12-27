#!/usr/bin/env bash
set -euo pipefail
report="$(cd -- "$(dirname -- "$0")" && pwd)"
if [[ "${1:-}" == --full ]]; then
  if [[ $# -ne 2 || -z "${2:-}" ]]; then
    printf '%s\n' 'Usage: check.sh --full NEW_DIR' >&2
    exit 2
  fi
  exec python3 -B "$report/check-machine.py" --build "$2"
fi

printf '%s\n' 'Scoped check of 40 modules and reference scripts. Use check.sh --full NEW_DIR for the machine audit and replay.'
lean_root="${1:-$report/../../../lean}"
work="$(mktemp -d)"
trap 'rm -rf -- "${work}"' EXIT
cd -- "$lean_root"
lean_path="$work:$(lake env printenv LEAN_PATH)"
modules=(VertexCoverGap VertexCoverFPTTarget VertexCoverMoments LeonStarUnisolvence ConcreteStarForms HasseGapReconstruction TypeWordLabeling CoMoMSupportDescent CoMoMDuality CoMoMExactLoop ExactPerturbation GeneralizedVandermonde CoMoMRestrictionPolynomial CoMoMContraction ConcreteStarDualKernel GapWords HasseSuffixCover CoMoMSectorMatrix CoMoMSectorIndices GapWordCoefficients CoMoMLocalSupport CoMoMDualMatrixKernel GapTupleCoefficients CoMoMGlobalKernel CoMoMIndexAdapter CoMoMGenericMinors CoMoMSquareSystem JumpMoments ExactBumpScore CoMoMParameterDegree CoMoMCoefficientGrowth CoMoMActualStep CoMoMActualLoop CoMoMRecursiveEvaluator CoMoMRecursiveGeneric HasseFixedCoreCount ModularMarkerOrder ModularJumpExchange ModularPrefix ModularRankPolynomial)
for f in "${modules[@]}"; do
  lake env env LEAN_PATH="$lean_path" lean -M49152 --root="$report" -o "$work/$f.olean" "$report/$f.lean" 2>&1 | tee "$work/$f.log"
done
python3 -B "$report/check-machine.py" --scoped-logs "$work" "${modules[@]}"
python3 "$report/le-vertex-cover-fpt.py"
python3 "$report/le-aomoto-check.py"

python3 "$report/modular-quotient-markers.py"
python3 "$report/modular-jump-replay.py"
python3 "$report/modular-pair-count.py"
