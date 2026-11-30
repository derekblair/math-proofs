#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
case "$1" in
  kernel) shift; { bash VerifyAngularBernstein.sh cat; printf '\n'; cat AngularTailLean.lean; } | "$@" ;;
  endpoint) shift; { cat AngularQuartic.lean; printf '\n'; cat AngularSexticLean.lean; } | "$@" ;;
  *) echo 'usage: VerifyAngularTail.sh {kernel|endpoint} command ...' >&2; exit 2 ;;
esac
