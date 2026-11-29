#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
emit() {
  case "$1" in
    pointwise|two-outside|fixed-contact|dual-a|dual-b|geometry-31-54|geometry-467|charge-295|hairy-five|point-*)
      cat "$src/C8MatchingBound.lean"
      printf '\n'
      tail -n +2 "$src/C8ActualWeightedIncidence.lean"
      printf '\n'
      tail -n +4 "$src/C8GenericPorts.lean"
      tail -n +3 "$src/C8PointwiseChartBounds.lean"
      case "$1" in
        two-outside)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +2 "$src/C8TwoOutsideCycle.lean" ;;
        fixed-contact)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +3 "$src/C8CapContactTypes.lean"
          tail -n +2 "$src/C8SingletonCharge.lean"
          tail -n +3 "$src/C8FixedContactDual.lean"
          tail -n +2 "$src/C8MatchingFiveContactDualPilot.lean" ;;
        dual-a|dual-b|geometry-31-54)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +3 "$src/C8CapContactTypes.lean"
          tail -n +2 "$src/C8SingletonCharge.lean"
          tail -n +3 "$src/C8FixedContactDual.lean"
          if [[ "$1" != geometry-31-54 ]]; then
            tail -n +2 "$src/C8LargeContactBank.lean"
            tail -n +3 "$src/C8ContactDualTable.lean"
          fi
          case "$1" in
            dual-a) tail -n +2 "$src/C8MatchingFiveDualA.lean" ;;
            dual-b) tail -n +2 "$src/C8MatchingFiveDualB.lean" ;;
            geometry-31-54)
              tail -n +2 "$src/C8TwoOutsideCycle.lean"
              tail -n +2 "$src/C8PairContactCut.lean"
              tail -n +3 "$src/C8ExteriorRowStock.lean"
              tail -n +2 "$src/C8MatchingFiveRows31And54.lean" ;;
          esac ;;
        geometry-467)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +3 "$src/C8CapContactTypes.lean"
          tail -n +2 "$src/C8SingletonCharge.lean"
          tail -n +3 "$src/C8FixedContactDual.lean"
          tail -n +2 "$src/C8LargeContactBank.lean"
          tail -n +3 "$src/C8ContactDualTable.lean"
          tail -n +2 "$src/C8TwoOutsideCycle.lean"
          tail -n +2 "$src/C8PairContactCut.lean"
          tail -n +3 "$src/C8ExteriorRowStock.lean"
          tail -n +2 "$src/C8OneShortRow.lean"
          tail -n +2 "$src/C8MatchingFiveGeometry.lean"
          tail -n +4 "$src/C8MatchingFiveChart467.lean" ;;
        charge-295)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +2 "$src/C8TwoOutsideCycle.lean"
          tail -n +2 "$src/C8PairContactCut.lean"
          tail -n +2 "$src/C8ContactCycleBank.lean"
          tail -n +3 "$src/C8CapContactTypes.lean"
          tail -n +2 "$src/C8SingletonCharge.lean"
          tail -n +3 "$src/C8FixedContactDual.lean"
          tail -n +3 "$src/C8SingleExteriorDual.lean"
          tail -n +2 "$src/C8MatchingFiveCharge295.lean" ;;
        hairy-five)
          tail -n +2 "$src/C8ActualContactMask.lean"
          tail -n +3 "$src/C8CapContactTypes.lean"
          tail -n +2 "$src/C8SingletonCharge.lean"
          tail -n +3 "$src/C8FixedContactDual.lean"
          tail -n +2 "$src/C8LargeContactBank.lean"
          tail -n +3 "$src/C8ContactDualTable.lean"
          tail -n +2 "$src/C8ShardedAtlas.lean"
          tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
          tail -n +2 "$src/C8HairyFive.lean"
          tail -n +4 "$src/C8MatchingFiveHairyChart.lean" ;;
        point-all)
          tail -n +2 "$src/C8ShardedAtlas.lean"
          tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
          for range in 2To31 31To101 101To193 193To285 285To377 377To471; do
            tail -n +3 "$src/C8MatchingFivePointwise$range.lean"
          done
          tail -n +7 "$src/C8MatchingFivePointwise.lean" ;;
        point-*)
          case "$1" in
            point-2-31|point-31-101|point-101-193|point-193-285|point-285-377|point-377-471) ;;
            *) return 2 ;;
          esac
          tail -n +2 "$src/C8ShardedAtlas.lean"
          tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
          local range="${1#point-}"
          tail -n +3 "$src/C8MatchingFivePointwise${range%-*}To${range#*-}.lean" ;;
      esac
      ;;
    charges)
      cat "$src/C8ActualWeightedIncidence.lean"
      tail -n +2 "$src/C8SingletonCharge.lean"
      ;;
    a|b|cd|core|atlas)
      cat "$src/C8MatchingBound.lean"
      tail -n +2 "$src/C8ShardedAtlas.lean"
      tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
      case "$1" in
        a) tail -n +2 "$src/C8MatchingFiveAtlasSeed0.lean" ;;
        b) tail -n +2 "$src/C8MatchingFiveAtlasSeeds1To3.lean" ;;
        cd) tail -n +2 "$src/C8MatchingFiveAtlasSeeds4To10.lean"
            tail -n +2 "$src/C8MatchingFiveAtlasSeeds11To17.lean" ;;
        core) tail -n +2 "$src/C8MatchingFiveAtlasCore.lean" ;;
        atlas)
          for module in C8MatchingFiveAtlasSeed0 C8MatchingFiveAtlasSeeds1To3 \
            C8MatchingFiveAtlasSeeds4To10 C8MatchingFiveAtlasSeeds11To17 C8MatchingFiveAtlasCore; do
            tail -n +2 "$src/$module.lean"
          done
          tail -n +6 "$src/C8MatchingFiveAtlas.lean" ;;
      esac
      ;;
    *) return 2 ;;
  esac
}
if [[ "${2:-}" == "--emit" ]]; then
  emit "${1:-core}"
else
  emit "${1:-core}" | "${LEAN:-lean}" --stdin
fi
