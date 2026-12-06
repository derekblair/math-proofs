#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat WeightedEvenPath.lean
  for f in WeightedCycleSupport.lean WeightedCycleLong.lean WeightedCycle.lean WeightedCycleDensity.lean WeightedLift.lean AmbientCore.lean TwoStarCycle.lean HeavySupply.lean HeavyCore.lean MatchingAugment.lean IncidenceCount.lean InternalEdges.lean HeavyMatchingCover.lean MatchingOrientation.lean NonHeavyEdgeBudget.lean QuadraticAssembly.lean MissingHeavyPath.lean PathDegeneracy.lean PreliminaryLinearAssembly.lean CoupledEdgeBudget.lean SingleDeficitDensity.lean CoupledCutoffAssembly.lean GeneralAttainment.lean SemicompletePath.lean MatchingCapBipartite.lean SpecialMatchingPaths.lean MatchingPathInduction.lean MatchingPathRepairs.lean MatchingPathTerminal.lean MatchingPairRelabel.lean MatchingCycleGlue.lean MatchingCapLeftLarge.lean MatchingCapRightP3.lean MatchingCapRightEdge.lean MatchingCapAssembly.lean SharpExtremalLarge.lean PathDensityCore.lean PathDensityOverlap.lean HamiltonClosureStep.lean HamiltonClosure.lean HamiltonClosureIterate.lean HamiltonDummy.lean HamiltonConnected.lean DenseBlockPath.lean DenseBlockPartition.lean DenseBlockPrescribed.lean DenseBlockLift.lean DenseBlockAmbientPath.lean DenseBlockReturn.lean CliqueBlockCycle.lean DenseMixedCycle.lean PathDensityTheorem.lean PathFourEquality.lean FourEqualityRails.lean HeavyCoreWeightLift.lean FourRailsWeight.lean UniformSquareRootArithmetic.lean CoverTriplePaths.lean UniformLinearArithmetic.lean FreshPools.lean ForcedHubAlternation.lean RichPortBlocks.lean RichPortFootprint.lean DenseWordCycle.lean DensePortCycle.lean GainHundredRichIndex.lean DenseRichPair.lean; do
    sed '/^import /d' "$f"
  done
} | "${LEAN:-lean}" -j1 --stdin
