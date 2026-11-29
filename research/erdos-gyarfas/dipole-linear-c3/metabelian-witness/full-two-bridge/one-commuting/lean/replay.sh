#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:?path to pinned Lean}" "${BASE:?source-built two-bridge base path}" "${MATHLIB:?pinned Mathlib checkout}"
sha256sum -c MANIFEST.sha256
t=$(mktemp); trap 'rm -f "$t"' EXIT
python3 emit_plant.py > "$t"
cmp "$t" BridgePlanted32.lean
LEAN_PATH="$BASE:$MATHLIB/.lake/build/lib/lean$(find "$MATHLIB/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')" "$LEAN" BridgePlanted32.lean
