#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyFiniteGrouped.sh cat
  for f in FiniteStirlingMass FiniteDirectMass IV1DefsForReplay IV1Assembly FiniteThreeRates FiniteSharpCap FiniteSharpRoute; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
