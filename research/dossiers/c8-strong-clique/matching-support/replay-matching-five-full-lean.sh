#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
emit() {
bash matching-support/replay-five-atlas-parts-lean.sh pointwise --emit
tail -n +2 C8MaximumMatchingCount.lean
for m in C8ShardedAtlas C8MatchingFiveAtlasPilot C8MatchingFiveAtlasSeed0 C8MatchingFiveAtlasSeeds1To3 C8MatchingFiveAtlasSeeds4To10 C8MatchingFiveAtlasSeeds11To17 C8MatchingFiveAtlasCore; do
  tail -n +2 "$m.lean"
done
tail -n +6 C8MatchingFiveAtlas.lean
for range in 2To31 31To101 101To193 193To285 285To377 377To471; do
  tail -n +3 "C8MatchingFivePointwise$range.lean"
done
tail -n +7 C8MatchingFivePointwise.lean
tail -n +4 C8MatchingFiveAssemble.lean
if [[ "${1:-}" == "--conditional" ]]; then return 0; fi
tail -n +2 C8ActualContactMask.lean
tail -n +3 C8CapContactTypes.lean
tail -n +2 C8SingletonCharge.lean
tail -n +3 C8FixedContactDual.lean
tail -n +2 C8LargeContactBank.lean
tail -n +3 C8ContactDualTable.lean
tail -n +2 C8MatchingFiveDualA.lean
tail -n +2 C8MatchingFiveDualB.lean
tail -n +2 C8TwoOutsideCycle.lean
tail -n +2 C8PairContactCut.lean
tail -n +3 C8ExteriorRowStock.lean
tail -n +2 C8MatchingFiveRows31And54.lean
tail -n +2 C8ContactCycleBank.lean
tail -n +3 C8SingleExteriorDual.lean
tail -n +2 C8MatchingFiveCharge295.lean
tail -n +2 C8OneShortRow.lean
tail -n +2 C8MatchingFiveGeometry.lean
tail -n +4 C8MatchingFiveChart467.lean
tail -n +2 C8HairyFive.lean
tail -n +4 C8MatchingFiveHairyChart.lean
tail -n +8 C8MatchingFiveCount.lean
}
if [[ "${1:-}" == "--emit" ]]; then
  emit "${2:-}"
else
  emit "${1:-}" | "${LEAN:-lean}" --stdin
fi
