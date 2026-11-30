#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mode=analytic
if [[ ${1:-} == full ]]; then mode=full; shift; fi
{
  bash VerifyPoissonQuick.sh cat
  for f in PoissonIntDev PoissonQuadratic PoissonSharpLog PoissonCompensated5600 PoissonTransfer5600 PoissonIntervalCells PoissonIntervalSecants PoissonIntervalRoute; do
    printf '\n\n'
    cat "$f.lean"
  done
  if [[ $mode == full ]]; then printf '\n\n'; cat PoissonSparse5600.lean; fi
} | "$@"
