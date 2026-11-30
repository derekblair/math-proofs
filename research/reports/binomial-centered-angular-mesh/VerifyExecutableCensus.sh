#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyCensus.sh cat
  printf '\n'
  cat CensusExecutableLean.lean
} | "$@"
