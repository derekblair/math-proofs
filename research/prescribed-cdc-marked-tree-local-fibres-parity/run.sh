#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
LEAN=${LEAN:-lean}
"$LEAN" -o TripodDefs.olean TripodDefs.lean
for i in $(seq 0 16); do
 if (( i == 14 )); then
  for j in $(seq 84 96); do "$LEAN" -o "TripodRow$j.olean" "TripodRow$j.lean"; done
 fi
 "$LEAN" -o "TripodChunk$i.olean" "TripodChunk$i.lean"
 printf 'ordinary kernel chunk %s passed\n' "$i"
done
"$LEAN" TripodResult.lean
