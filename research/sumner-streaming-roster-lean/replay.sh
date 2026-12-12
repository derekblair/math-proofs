#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp RootedEnumerator.lean ActualRootedRoster.lean SyntaxTree.lean ProjectedUnrootedRoster.lean PeeledReceipt.lean RosterCertificate.lean StreamingRoster.lean PeeledRowWitness.lean inputs/*.lean "$d/"
src=$(pwd)
export LEAN_PATH="$d${LEAN_PATH:+:$LEAN_PATH}"
cd "$d"
{
  for module in SignedRoster ForestAssembly TreeAttachment MarkedLeafCut ActualRootEncoding RootNormalize RootIsoFibers UnrootedKey RootedEnumerator ActualRootedRoster SyntaxTree ProjectedUnrootedRoster RosterCertificate CenterKey LeafPeelKey PeeledReceipt StreamingRoster PeeledRowWitness; do
    "${LEAN:-lean}" -j1 -o "$module.olean" "$module.lean" || { cat LEAN.log >&2; exit 1; }
  done
} > LEAN.log
cmp "$src/LEAN.log" LEAN.log
if grep -E 'sorryAx|Lean.ofReduceBool|warning:|error:' LEAN.log; then exit 1; fi
cat LEAN.log
