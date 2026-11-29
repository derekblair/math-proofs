#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
ZER=${ZERO_NORM_LEAN_DIR:-../zero-norm-lean}
MOD=${ZERO_NORM_SMALL_DIR:-../zero-norm-small-image}
A=$(mktemp -d)
trap 'rm -rf "$A"' EXIT
shared=(ReachableSquare SlitGeometry CubicOrigin CubicDifference CubicProjectionArithmetic CubicZeroNormAvoid CubicZeroNormActual CubicZeroNormOrigin)
new=(CubicSmallStructure CubicSmallLift CubicSmallTransfer CubicSmallActual CubicZeroAnyImage CubicZeroAnyOrigin)
for m in "${shared[@]}"; do cp "$ZER/$m.lean" "$A/"; done
cp "$MOD/CubicSmallModels.lean" "$A/"
for m in "${new[@]}"; do cp "$m.lean" "$A/"; done
cd "$A"
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
for m in "${shared[@]}" CubicSmallModels "${new[@]}"; do
  "$LEAN" -j1 -Dlinter.unusedSimpArgs=false -o "$m.olean" "$m.lean"
done
