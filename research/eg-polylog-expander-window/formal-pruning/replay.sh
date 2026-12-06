#!/bin/sh
set -eu
: "${LEAN_BIN:?path to pinned Lean executable}"
: "${MATHLIB_ROOT:?path to built pinned Mathlib checkout}"
pkg=$(find "$MATHLIB_ROOT/.lake/packages" -path "*/.lake/build/lib/lean" -type d -printf "%p:" | sed 's/:$//')
LEAN_PATH="$MATHLIB_ROOT/.lake/build/lib/lean:$pkg" "$LEAN_BIN" BufferedPruning.lean
