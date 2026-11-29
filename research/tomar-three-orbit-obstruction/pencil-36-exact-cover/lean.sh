#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="${LEAN:-lean}"
if [[ -n "${LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$PWD:$LEAN_PATH"
else
  M="${MATHLIB_ROOT:?Set MATHLIB_ROOT to the compiled pinned Mathlib checkout, or set LEAN_PATH}"
  export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
fi
"$L" "$@"
