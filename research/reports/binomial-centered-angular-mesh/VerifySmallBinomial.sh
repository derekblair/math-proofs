#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyNormalAssemble.sh cat
  printf '\n'
  bash VerifySmallConvex.sh cat | sed '1{/^import Mathlib$/d;}'
  printf '\n'
  cat SmallBinomialLean.lean
  printf '\n'
  cat NormalAndSmallLean.lean
} | "$@"
