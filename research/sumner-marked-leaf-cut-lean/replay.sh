#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp MarkedLeafCut.lean inputs/TreeAttachment.lean "$d/"
src=$(pwd)
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
cd "$d"
{
  "${LEAN:-lean}" -j1 -o TreeAttachment.olean TreeAttachment.lean
  "${LEAN:-lean}" -j1 MarkedLeafCut.lean
} > LEAN.log
cmp "$src/LEAN.log" LEAN.log
if grep -E 'sorryAx|Lean.ofReduceBool|warning:|error:' LEAN.log; then exit 1; fi
cat LEAN.log
