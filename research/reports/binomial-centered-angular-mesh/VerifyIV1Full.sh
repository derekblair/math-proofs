#!/usr/bin/env bash
set -euo pipefail
checkout=$1
tsv=$(realpath "$2")
shift 2
cd -- "$(dirname -- "$0")"
{
  bash VerifyIV1Conditional.sh "$checkout" cat
  printf '\n\n%s\nend AgrawalIV1\n' "$(sed '/^def cachedRowNumerator /,$d' CachedCensusLean.lean)"
  for f in FiniteModeBlock FiniteIntervalDev FiniteIntervalRow FiniteIntervalSecants FiniteIntervalRoute FiniteSlabFamily FiniteStirlingMass FiniteDirectMass FiniteThreeRates FiniteSharpCap FiniteSharpRoute FiniteCurvatureChord FiniteCurvatureDerivative FiniteTiltCurvature FiniteCurvatureSum FiniteCurvatureFold FiniteCurvatureInteger FiniteMixedCell FiniteMixedSlab FiniteMixedEmitBase; do
    printf '\n\n'
    cat "$f.lean"
  done
  printf '\n\n'
  python3 emit-finite-mixed-lean.py "$tsv"
  printf '\n\n'
  cat IV1FinalLean.lean
} | "$@"
