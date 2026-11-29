#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
case "${1:-}" in
  "")
    {
      cat "$src/C8MatchingBound.lean"
      tail -n +2 "$src/C8ShardedAtlas.lean"
      tail -n +2 "$src/C8MatchingFiveAtlasPilot.lean"
    } | "${LEAN:-lean}" --stdin
    ;;
  --hairy-five)
    {
      cat "$src/C8MatchingBound.lean"
      tail -n +2 "$src/C8HairyFive.lean"
    } | "${LEAN:-lean}" --stdin
    ;;
  *) exit 2 ;;
esac
