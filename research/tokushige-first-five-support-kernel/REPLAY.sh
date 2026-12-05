#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
{
  cat ../tokushige-first-five-support-dpll/TokushigeFiveSupportPilot.lean
  printf '\n'
  sed '1{/^import Std$/d;}' TokushigeFiveDPLLKernel.lean
  printf '\n'
  cat TokushigeFiveDPLLShard481.lean
  printf '\n'
  cat TokushigeFiveDPLLRootGlue.lean
} | "${LEAN:-lean}" -j 1 -M 3000 --stdin
