#!/bin/sh
# Rebuild the recovered modules against the immutable #219 source baseline.
# Usage: LEAN=/path/to/lean LEAN_PATH=... ./replay.sh /path/to/math-proofs
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
checkout=${1:-"$src/../.."}
baseline=9eb3c11294583b8e213e8186358bd165584cec68
directory=research/sumner-streaming-roster-lean
cd "$src"
sha256sum -c SOURCE.sha256
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
git -C "$checkout" cat-file -e "$baseline^{commit}" || {
  echo "Missing immutable #219 baseline commit $baseline in the supplied checkout." >&2
  exit 1
}
for m in SignedRoster ForestAssembly TreeAttachment MarkedLeafCut ActualRootEncoding RootNormalize RootIsoFibers UnrootedKey CenterKey LeafPeelKey; do
  git -C "$checkout" show "$baseline:$directory/inputs/$m.lean" > "$work/$m.lean"
done
for m in RootedEnumerator ActualRootedRoster SyntaxTree; do
  git -C "$checkout" show "$baseline:$directory/$m.lean" > "$work/$m.lean"
done
cp "$src"/*.lean "$work/"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
cd "$work"
sha256sum -c "$src/BASELINE.sha256"
for m in SignedRoster ForestAssembly TreeAttachment MarkedLeafCut ActualRootEncoding RootNormalize RootIsoFibers UnrootedKey RootedEnumerator ActualRootedRoster SyntaxTree CenterKey LeafPeelKey; do
  "${LEAN:-lean}" -j1 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { cat "$m.log" >&2; exit 1; }
done
for m in ReversalCounts MarkedEdgeCut EdgeRootedCount CenterStep DissymmetryMarks DissymmetryQuotient DissymmetryCardinal; do
  "${LEAN:-lean}" -j1 -o "$m.olean" "$m.lean" >> LEAN.log 2>&1 || { cat LEAN.log >&2; exit 1; }
done
if grep -E 'sorryAx|Lean.ofReduceBool|warning:|error:' LEAN.log; then exit 1; fi
cmp "$src/PRE-RESET-AXIOMS.log" LEAN.log
cat LEAN.log
