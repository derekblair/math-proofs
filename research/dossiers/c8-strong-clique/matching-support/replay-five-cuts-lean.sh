#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
case "${1:-}" in
  "")
    { cat "$src/C8MatchingBound.lean"; tail -n +2 "$src/C8MatchingFiveGeometry.lean"; } | "${LEAN:-lean}" --stdin ;;
  --contacts)
    {
      cat "$src/C8MatchingBound.lean"
      printf '\n'
      tail -n +2 "$src/C8ActualWeightedIncidence.lean"
      printf '\n'
      tail -n +4 "$src/C8GenericPorts.lean"
      tail -n +2 "$src/C8ActualContactMask.lean"
    } | "${LEAN:-lean}" --stdin ;;
  *) exit 2 ;;
esac
