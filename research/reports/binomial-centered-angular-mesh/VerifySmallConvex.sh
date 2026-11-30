#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat PoissonCubicAnalytic.lean
  printf '\n'
  cat SmallInterpolationLean.lean
  printf '\n'
  cat EntropyAtomLean.lean
  printf '\n'
  cat SmallConvexLean.lean
} | "$@"
