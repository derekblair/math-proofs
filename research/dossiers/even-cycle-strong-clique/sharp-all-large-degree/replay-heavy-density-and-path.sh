#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat WeightedEvenPath.lean
  for f in WeightedCycleSupport.lean WeightedCycleLong.lean WeightedCycle.lean WeightedCycleDensity.lean WeightedLift.lean AmbientCore.lean TwoStarCycle.lean HeavySupply.lean HeavyCore.lean MatchingAugment.lean IncidenceCount.lean InternalEdges.lean HeavyMatchingCover.lean MatchingOrientation.lean NonHeavyEdgeBudget.lean QuadraticAssembly.lean MissingHeavyPath.lean PathDegeneracy.lean PathDensityCore.lean PathDensityOverlap.lean PathDensityTheorem.lean HeavyCoreErdosGallai.lean HeavyEvenPathLift.lean; do
    sed '/^import /d' "$f"
  done
} | "${LEAN:-lean}" -j1 --stdin
