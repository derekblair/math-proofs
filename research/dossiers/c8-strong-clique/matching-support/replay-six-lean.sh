#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
# The imported modules' options and scoped notation are already set here.
{
  cat "$src/C8MatchingBound.lean"
  printf '\n'
  tail -n +2 "$src/C8ActualWeightedIncidence.lean"
  printf '\n'
  tail -n +2 "$src/C8MaximumMatchingCount.lean"
  tail -n +7 "$src/C8MatchingSixCount.lean"
} | "${LEAN:-lean}" --stdin
