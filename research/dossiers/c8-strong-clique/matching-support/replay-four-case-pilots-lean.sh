#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
emit() {
  bash matching-support/replay-four-pilots-lean.sh stock --emit
  case "$1" in
    hairy)
      for m in C8HairyFive C8HairyFourGeometry C8HairyFourCount; do
        sed '/^import /d' "$m.lean"
      done ;;
    cases)
      for m in C8SingletonCharge C8FixedContactDual C8SingleExteriorDual \
        C8PairedCoverReplay C8RegularPairedScopes; do
        sed '/^import /d' "$m.lean"
      done
      cat C8MatchingFourForced286.inc C8MatchingFourEarly2621Cap6.inc \
        C8MatchingFourEarly1821Cap6.inc C8MatchingFourRegularPilot.inc ;;
    *) return 2 ;;
  esac
}
case "$#" in
  1) emit "$1" | "${LEAN:-lean}" --stdin ;;
  2) [[ "$2" == --emit ]] || exit 2; emit "$1" ;;
  *) exit 2 ;;
esac
