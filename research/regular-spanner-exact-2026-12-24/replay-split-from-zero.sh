#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
ROOT="$PWD"
: "${LEAN:?Path to pinned Lean 4.35.0}"
: "${MATHLIB_LEAN_PATH:?Existing pinned package library directories}"
: "${LEAN_MEMORY_MB:?Approved machine-specific cap in MiB}"
(cd original && sha256sum -c SOURCE-SHA256SUMS)
(cd delta/src && sha256sum -c ../staged.sha256)
echo "c9f0931df9449667ab692278c352f41be97180a062310248db101b3655ae672e  GlobalSimpleGraphBridge.lean" | sha256sum -c
test "$(wc -l < original/build-order.txt)" -eq 1127
test "$(sed -n '943p' original/build-order.txt)" = AnchorNine.lean
mkdir -p original/build
export LEAN_PATH="$ROOT/original/build:$MATHLIB_LEAN_PATH"
while IFS= read -r module; do
  mkdir -p "original/build/$(dirname "$module")"
  printf 'VERIFY PREFIX %s\n' "$module"
  "$LEAN" --trust=0 -DwarningAsError=true -M "$LEAN_MEMORY_MB" -j1 -R "$ROOT/original/src" -o "original/build/${module%.lean}.olean" "original/src/$module"
done < <(head -942 original/build-order.txt)
export FROZEN_REPLAY_ROOT="$ROOT/original" BRIDGE_SOURCE="$ROOT/GlobalSimpleGraphBridge.lean"
bash delta/replay-delta.sh
