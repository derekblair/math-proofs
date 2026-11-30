#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyPoisson5600.sh cat
  printf '\n%s\nend AgrawalIV1\n' "$(sed '/^def cachedRowNumerator /,$d' CachedCensusLean.lean)"
  for f in FiniteModeBlock FiniteIntervalDev FiniteIntervalRow FiniteIntervalSecants FiniteIntervalRoute FiniteSlabFamily; do
    printf '\n\n'
    cat "$f.lean"
  done
} | "$@"
