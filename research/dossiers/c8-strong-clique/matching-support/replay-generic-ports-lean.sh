#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")/.." && pwd)"
{
  cat "$src/C8MatchingBound.lean"
  printf '\n'
  tail -n +2 "$src/C8ActualWeightedIncidence.lean"
  printf '\n'
  tail -n +4 "$src/C8GenericPorts.lean"
} | "${LEAN:-lean}" --stdin
