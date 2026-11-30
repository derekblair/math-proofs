#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$1" in
  corrections)
    shift
    { cat NormalUnimodal.lean; printf '\n'; cat NormalCorrectionsLean.lean; } | "$@"
    ;;
  outside)
    shift
    { cat NormalCurvature.lean; printf '\n'; cat NormalOutsideLean.lean; } | "$@"
    ;;
  *) echo 'usage: VerifyNormalCorrections.sh {corrections|outside} command ...' >&2; exit 2 ;;
esac
