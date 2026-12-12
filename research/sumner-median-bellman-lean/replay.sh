#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp MedianBellman.lean ExistingScoreBridge.lean inputs/MedianFeedbackLocal.lean "$d"
source=$(pwd)
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
cd "$d"
{
  "${LEAN:-lean}" -j1 -o MedianBellman.olean MedianBellman.lean
  "${LEAN:-lean}" -j1 -o MedianFeedbackLocal.olean MedianFeedbackLocal.lean
  "${LEAN:-lean}" -j1 ExistingScoreBridge.lean
} > LEAN.log
cmp "$source/LEAN.log" LEAN.log
if grep -E 'sorryAx|Lean.ofReduceBool|warning:|error:' LEAN.log; then exit 1; fi
cat LEAN.log
