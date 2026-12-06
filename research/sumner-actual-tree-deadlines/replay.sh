#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
tree=${TREE_SOURCE:-"$src/inputs/tree"}
median=${MEDIAN_SOURCE:-"$src/inputs/median"}
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
first='MedianFeedbackLocal MedianOrderCore MedianAllocation MedianIndexedGlue MedianIndexedAllocation MedianSplitBudget MedianSplitEmbedding MedianDeadlineEmbedding'
for m in $first; do cp "$median/$m.lean" "$build/"; done
for m in TreeAttachment TreeOrientation; do cp "$tree/$m.lean" "$build/"; done
cp "$src/ActualTreeDeadline.lean" "$build/"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cd "$build"
for m in $first TreeAttachment TreeOrientation ActualTreeDeadline; do
  "${LEAN:-lean}" -j1 --root="$build" -o "$m.olean" "$m.lean"
done
