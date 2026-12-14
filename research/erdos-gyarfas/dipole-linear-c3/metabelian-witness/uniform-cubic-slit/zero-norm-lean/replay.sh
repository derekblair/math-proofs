#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
"$LEAN" --version
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
cp CubicZeroNormAvoid.lean emitted.expected
python3 emit_avoid.py
cmp emitted.expected CubicZeroNormAvoid.lean
rm emitted.expected
for M in ReachableSquare SlitGeometry CubicOrigin CubicDifference CubicProjectionArithmetic CubicZeroNormAvoid CubicZeroNormActual; do
  "$LEAN" -Dlinter.unusedSimpArgs=false -o "$M.olean" "$M.lean"
done
"$LEAN" CubicZeroNormOrigin.lean
