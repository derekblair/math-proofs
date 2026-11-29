#!/bin/bash
set -euo pipefail
M=${MATHLIB_ROOT:?set MATHLIB_ROOT to the built pinned mathlib4 checkout}
L=${LEAN_BIN:-lean}
export LEAN_PATH=".:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd:)${LEAN_PATH:+:$LEAN_PATH}"
exec "$L" "$@"
