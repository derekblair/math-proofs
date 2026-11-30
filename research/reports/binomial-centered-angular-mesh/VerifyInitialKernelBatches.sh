#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyExecutableCensus.sh cat
  printf '\n'
  cat InitialKernelBatches.lean
} | "$@"
