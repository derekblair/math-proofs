#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
{
  bash VerifySecantCensus.sh cat
  printf '\n'
  cat CoarseGridLean.lean
  printf '\n'
  cat PoissonTransferLean.lean
  printf '\n'
  cat PoissonCertificateLean.lean
} | "$@"
