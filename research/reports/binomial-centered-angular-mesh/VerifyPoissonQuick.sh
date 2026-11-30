#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyPoissonBlocked.sh cat
  for f in PoissonAtanh3 PoissonAtanhDev PoissonQuickNumeric PoissonQuickCells PoissonQuickRows; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
