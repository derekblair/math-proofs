#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
T="${TOOLCHAIN_ROOT:-/workspace/shared/peter-math-toolchain}"
M="${MATHLIB_ROOT:-$T/mathlib4}"
L="${LEAN:-$T/lean-4.27.0-linux/bin/lean}"
if [[ -n "${LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$PWD:$LEAN_PATH"
else
  export LEAN_PATH="$PWD:$M/.lake/build/lib/lean:$(find "$M/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)"
fi
"$L" "$@"
