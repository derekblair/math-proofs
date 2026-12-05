#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
modules='MedianFeedbackLocal MedianOrderCore MedianAllocation MedianIndexedGlue MedianIndexedAllocation MedianSplitBudget MedianSplitEmbedding MedianDeadlineEmbedding'
for m in $modules; do cp "$src/$m.lean" "$build/"; done
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cd "$build"
for m in $modules; do
  "${LEAN:-lean}" -j1 --root="$build" -o "$m.olean" "$m.lean"
done
