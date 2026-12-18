#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT HUP INT TERM
cp "$src"/MedianAllocation.lean "$src"/MedianIndexedGlue.lean "$src"/MedianIndexedAllocation.lean "$src"/MedianIndexedEmbedding.lean "$build/"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cd "$build"
for m in MedianAllocation MedianIndexedGlue MedianIndexedAllocation MedianIndexedEmbedding; do
  "${LEAN:-lean}" -j1 --root="$build" -o "$m.olean" "$m.lean"
done
