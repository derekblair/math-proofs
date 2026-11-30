#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifyTail.sh cat
  printf '\n'
  sed '1{/^import Mathlib$/d;}' FixedPointTablesLean.lean
  printf '\n'
  cat CensusLean.lean
} | "$@"
