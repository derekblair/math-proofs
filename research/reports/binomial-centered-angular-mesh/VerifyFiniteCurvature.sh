#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyFiniteSharp.sh cat
  for f in FiniteCurvatureChord FiniteCurvatureDerivative FiniteTiltCurvature FiniteCurvatureSum FiniteCurvatureFold FiniteCurvatureInteger FiniteMixedCell FiniteMixedSlab; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
