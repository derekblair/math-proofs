#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
emit() {
  case "$1" in
    pointwise|two-outside|point-2-31|point-31-101)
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
        point-2-31|point-31-101)
          tail -n +2 "$src/C8ShardedAtlas.lean"
          tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
          if [[ "$1" == point-2-31 ]]; then
            tail -n +3 "$src/C8MatchingFivePointwise2To31.lean"
          else
            tail -n +3 "$src/C8MatchingFivePointwise31To101.lean"
          fi ;;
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
