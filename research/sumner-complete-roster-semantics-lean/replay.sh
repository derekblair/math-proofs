#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp RootedEnumerator.lean ActualRootedRoster.lean SyntaxTree.lean ProjectedUnrootedRoster.lean inputs/*.lean "$d/"
src=$(pwd)
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
cd "$d"
{
  for module in SignedRoster ForestAssembly TreeAttachment MarkedLeafCut ActualRootEncoding RootNormalize RootIsoFibers UnrootedKey RootedEnumerator ActualRootedRoster SyntaxTree ProjectedUnrootedRoster; do
    "${LEAN:-lean}" -j1 -o "$module.olean" "$module.lean"
  done
} > LEAN.log
cmp "$src/LEAN.log" LEAN.log
if grep -E 'sorryAx|Lean.ofReduceBool|warning:|error:' LEAN.log; then exit 1; fi
cat LEAN.log
