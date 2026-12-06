#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  cat WeightedEvenPath.lean
  sed '/^import /d' WeightedCycleSupport.lean
  sed '/^import /d' WeightedCycleLong.lean
  sed '/^import /d' WeightedCycle.lean
  sed '/^import /d' WeightedCycleDensity.lean
  sed '/^import /d' WeightedLift.lean
} | "${LEAN:-lean}" -j1 --stdin
