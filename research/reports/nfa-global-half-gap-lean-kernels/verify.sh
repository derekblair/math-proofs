#!/usr/bin/env bash
# Run from a math-proofs checkout with its pinned Lake dependencies built.
set -euo pipefail
report="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --version
for name in PumpMonoid SupportMatrices LengthPeriod RamseyPairs BadHypergraph CrossingCharge SccTraceBudget TraceMatrix WordRuns ExactShortening BufferedWindows ActualRunSccBudget LiteralWordRuns LiteralRunCrossings AcceptingCrossingCharge GoodHomogeneousWindows LiteralPathTransport WeightedBlockWords WeightedBlockPathTransport SquareScale SparseBudget ExtractedWindowPieces SelectedWindowNotAll PumpedWindowPositions PositiveTraceRun ObservedSeamPositions TraceActualPositions BufferedTraceIntegration BufferedGrowth QuadraticFamilyTransfer SparseWordSelection EnrichedSupportTags ResidueDichotomy EnrichedSelectionBridge HalfDegreeGap ProductiveTrim GeneralHalfDegreeGap ExclusiveBranches; do
  lake env lean --root="$report" -o "$tmp/$name.olean" "$report/$name.lean"
done
