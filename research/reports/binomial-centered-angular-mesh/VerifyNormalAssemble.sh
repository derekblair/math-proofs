#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyNormalSummands.sh cat
  printf '\n'
  cat BinomialTailLean.lean
  printf '\n'
  sed '1{/^import Mathlib$/d;}' NormalMidpoint.lean
  printf '\n'
  sed '1{/^import Mathlib$/d;}' NormalUnimodal.lean
  printf '\n'
  cat NormalCorrectionsLean.lean
  printf '\n'
  cat NormalOutsideLean.lean
  printf '\n'
  sed '1{/^import Mathlib$/d;}' NormalBudget.lean
  printf '\n'
  cat NormalAssembleLean.lean
} | "$@"
