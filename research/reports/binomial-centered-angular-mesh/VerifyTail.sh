#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
base="${BINOMIAL_TILT_SOURCE:-../binomial-angular-kl-half-power/BinomialTilt.lean}"
{
  cat "$base"
  printf '\n'
  cat BinomialTailLean.lean
  printf '\n'
  sed '1{/^import Mathlib$/d;}' FiniteBlockLean.lean
  printf '\n'
  cat SparseTailLean.lean
} | "$@"
