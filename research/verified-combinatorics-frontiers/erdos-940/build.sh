#!/usr/bin/env bash
set -euo pipefail
M=${MATHLIB_DIR:?Set MATHLIB_DIR to a prebuilt Mathlib checkout at the recorded revision}
export LEAN_PATH=".:$M/.lake/build/lib/lean:$(printf '%s:' "$M"/.lake/packages/*/.lake/build/lib/lean)"
exec "${LEAN_BIN:-lean}" "$@"
