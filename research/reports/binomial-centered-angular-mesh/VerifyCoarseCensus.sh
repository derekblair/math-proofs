#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "${1:-}" in
  coarse-batch) tail=CoarseFirstTwelve.lean ;;
  cached) tail=CachedCensusLean.lean ;;
  fine-batch) tail=SecantFirstEight.lean ;;
  *) echo "usage: $0 {coarse-batch|cached|fine-batch} COMMAND..." >&2; exit 2 ;;
esac
shift
{
  bash VerifySecantCensus.sh cat
  if [ "$tail" != SecantFirstEight.lean ]; then
    printf '\n'
    cat CoarseGridLean.lean
  fi
  printf '\n'
  cat "$tail"
} | "$@"
