#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyPoissonTransfer.sh cat
  for f in PoissonBlockMonotonicity ClippedBlockFold PoissonBlockedRows; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
