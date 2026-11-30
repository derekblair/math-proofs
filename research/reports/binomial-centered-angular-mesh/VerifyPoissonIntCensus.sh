#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyPoissonQuick.sh cat
  for f in PoissonIntDev PoissonIntCells PoissonIntRows PoissonIntChecker PoissonIntCensus PoissonLargeSparse; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
