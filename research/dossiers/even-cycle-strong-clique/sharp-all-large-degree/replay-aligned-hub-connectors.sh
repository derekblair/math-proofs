#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat WeightedEvenPath.lean
  for f in WeightedCycleSupport.lean WeightedCycleLong.lean WeightedCycle.lean WeightedCycleDensity.lean WeightedLift.lean AmbientCore.lean TwoStarCycle.lean HeavySupply.lean HeavyCore.lean MatchingAugment.lean IncidenceCount.lean InternalEdges.lean HeavyMatchingCover.lean MatchingOrientation.lean NonHeavyEdgeBudget.lean QuadraticAssembly.lean MissingHeavyPath.lean PathDegeneracy.lean PreliminaryLinearAssembly.lean CoupledEdgeBudget.lean SingleDeficitDensity.lean CoupledCutoffAssembly.lean GeneralAttainment.lean SemicompletePath.lean MatchingCapBipartite.lean SpecialMatchingPaths.lean MatchingPathInduction.lean MatchingPathRepairs.lean MatchingPathTerminal.lean MatchingPairRelabel.lean MatchingCycleGlue.lean MatchingCapLeftLarge.lean MatchingCapRightP3.lean MatchingCapRightEdge.lean MatchingCapAssembly.lean SharpExtremalLarge.lean PathDensityCore.lean PathDensityOverlap.lean PathDensityTheorem.lean HeavyCoreErdosGallai.lean HeavyEvenPathLift.lean HeavyPartnerSaving.lean FlexibleEdgeBudget.lean SharpExtremalSeven.lean IndependentMateBudget.lean LargeLightPair.lean LightPairSavings.lean LightPairOmittedSaving.lean SharpExtremalMinusOne.lean PathFourEquality.lean FourEqualityRails.lean HeavyCoreWeightLift.lean FourRailsWeight.lean FourRailsNodup.lean FourEqualityCycle.lean HeavyThreeStrict.lean SharpExtremalNextDegree.lean UniformSquareRootArithmetic.lean CoverTriplePaths.lean UniformLinearArithmetic.lean CliqueBlockCycle.lean FreshPools.lean ForcedHubAlternation.lean RichPortBlocks.lean RichPortFootprint.lean SplitFreshPools.lean CoverBlockGlue.lean HubBlockPack.lean AlignedHubConnectors.lean; do
    sed '/^import /d' "$f"
  done
} | "${LEAN:-lean}" -j1 --stdin
