#!/usr/bin/env bash
set -euo pipefail
ulimit -c 0
cd "$(dirname "$0")"
DELTA="$PWD"
: "${FROZEN_REPLAY_ROOT:?Original extracted source bundle and the 942 independently compiled modules}"
: "${LEAN:?Exact pinned Lean 4.35.0 path}"
: "${MATHLIB_LEAN_PATH:?Pinned golden cache library directories}"
: "${LEAN_MEMORY_MB:?Approved machine-specific memory cap in MiB}"
FROZEN="$(cd "$FROZEN_REPLAY_ROOT" && pwd)"
test "$DELTA" != "$FROZEN"
(cd "$FROZEN" && sha256sum -c SOURCE-SHA256SUMS)
(cd "$DELTA/src" && sha256sum -c ../staged.sha256)
test "$(wc -l < "$FROZEN/build-order.txt")" -eq 1127
test "$(sed -n '943p' "$FROZEN/build-order.txt")" = AnchorNine.lean
test "$(sha256sum "$FROZEN/src/AnchorNine.lean" | cut -d' ' -f1)" = 0e2d7f15be9c122844d5d26eec863e7eae02ade48b7d21c94d7fc8173557df56
test "$(sha256sum "$FROZEN/src/AnchorEight.lean" | cut -d' ' -f1)" = 414bbc2b3536b380c1df060c531c1048227a354c614a6c02b22d91ed6d6fc2f3
while IFS= read -r module; do test -s "$FROZEN/build/${module%.lean}.olean"; done < <(head -942 "$FROZEN/build-order.txt")
test "$(wc -l < delta-order.txt)" -eq 135
test "$(sort -u delta-order.txt | wc -l)" -eq 135
test "$(tail -1 delta-order.txt)" = AnchorNine.lean
"$LEAN" --version
mkdir -p "$DELTA/build"
export LEAN_PATH="$DELTA/build:$FROZEN/build:$MATHLIB_LEAN_PATH"
while IFS= read -r module; do
  mkdir -p "$DELTA/build/$(dirname "$module")"
  printf 'VERIFY DELTA %s\n' "$module"
  "$LEAN" --trust=0 -DwarningAsError=true -M "$LEAN_MEMORY_MB" -j1 -R "$DELTA/src" -o "$DELTA/build/${module%.lean}.olean" "$DELTA/src/$module"
done < delta-order.txt
while IFS= read -r module; do
  mkdir -p "$DELTA/build/$(dirname "$module")"
  printf 'VERIFY REMAINDER %s\n' "$module"
  "$LEAN" --trust=0 -DwarningAsError=true -M "$LEAN_MEMORY_MB" -j1 -R "$FROZEN/src" -o "$DELTA/build/${module%.lean}.olean" "$FROZEN/src/$module"
done < <(tail -n +944 "$FROZEN/build-order.txt")
if [[ -n "${BRIDGE_SOURCE:-}" ]]; then
  test "$(sha256sum "$BRIDGE_SOURCE" | cut -d' ' -f1)" = c9f0931df9449667ab692278c352f41be97180a062310248db101b3655ae672e
  "$LEAN" --trust=0 -DwarningAsError=true -M "$LEAN_MEMORY_MB" -j1 "$BRIDGE_SOURCE"
fi
