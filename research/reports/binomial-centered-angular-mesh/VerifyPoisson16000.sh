#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
mode=analytic
if [[ ${1:-} == full ]]; then mode=full; shift; fi
{
  if [[ $mode == full ]]; then bash VerifyPoissonIntCensus.sh cat
  else bash VerifyPoissonQuick.sh cat
  fi
  for f in PoissonQuadratic PoissonCompensatedFactor PoissonTransfer16000; do
    printf '\n\n'
    cat "$f.lean"
  done
  if [[ $mode == full ]]; then printf '\n\n'; cat PoissonSparse16000.lean; fi
} | "$@"
