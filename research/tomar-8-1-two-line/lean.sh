#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
M="${MATHLIB_ROOT:?set MATHLIB_ROOT to a built Mathlib checkout pinned to a3a10db0e9d66acbebf76c5e6a135066525ac900}"
L="${LEAN:-lean}"
if [[ -n "${LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$PWD:$LEAN_PATH"
else
  export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
fi
"$L" "$@"
