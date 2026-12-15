#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build() {
  case "$1" in
    close)
      bash matching-support/replay-four-integrated-lean.sh 0 24 --emit
      for m in C8MatchingFourAtlasCore C8MatchingFourAssemble C8MatchingFourClose; do
        sed '/^import /d' "$m.lean"
      done
      python3 -B matching-support/emit_k4_rows_close.py 0:24
      printf '\n'
      sed '1{/^import /d;}' C8HairySevenWitness.lean
      ;;
    fragment)
      bash matching-support/replay-four-case-pilots-lean.sh hairy --emit
      for m in C8SingletonCharge C8FixedContactDual C8SingleExteriorDual C8PairedCoverReplay C8RegularPairedScopes; do
        sed '/^import /d' "$m.lean"
      done
      cat C8MatchingFourForced286.inc
      python3 -B matching-support/emit_k4_exception_join.py --fragment 0,286
      ;;
    *) exit 2;;
  esac
}
case "$#" in
  1) build "$1" | "${LEAN:-lean}" --stdin ;;
  2) [[ "$2" == --emit ]] || exit 2; build "$1" ;;
  *) exit 2 ;;
esac
