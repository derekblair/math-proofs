#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
prefix=no
if [[ ${1:-} == prefix ]]; then prefix=yes; shift; fi
{
  bash VerifyPoissonQuick.sh cat
  printf '\n\n'; cat PoissonQuickChecker.lean
  printf '\n\n'; cat PoissonIntDev.lean
  if [[ $prefix == yes ]]; then printf '\n\n'; cat PoissonQuickPrefix.lean; fi
} | "$@"
