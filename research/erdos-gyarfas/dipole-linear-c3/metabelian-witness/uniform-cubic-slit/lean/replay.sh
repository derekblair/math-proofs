#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
"$LEAN" --version
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
"$LEAN" -o ReachableSquare.olean ReachableSquare.lean
"$LEAN" -o SlitGeometry.olean SlitGeometry.lean
"$LEAN" CubicOrigin.lean
