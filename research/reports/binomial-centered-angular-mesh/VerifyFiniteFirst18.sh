#!/usr/bin/env bash
set -euo pipefail
tsv=$(realpath "$1"); shift
cd -- "$(dirname -- "$0")"
{
  bash VerifyFiniteSharp.sh cat
  printf '\n\n'
  cat FiniteSharpEmitBase.lean
  printf '\n\n'
  python3 emit-finite-sharp-lean.py "$tsv" --last 18
} | "$@"
