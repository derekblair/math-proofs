#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
SOURCE=${ZERO_NORM_LEAN_DIR:-../zero-norm-lean}
A=$(mktemp -d)
trap 'rm -rf "$A"' EXIT
cp "$SOURCE"/{ReachableSquare,SlitGeometry}.lean "$A"
python3 -B verify.py | diff - VERIFY.log
python3 -B emit_lean.py > "$A/CubicSmallModels.lean"
cmp CubicSmallModels.lean "$A/CubicSmallModels.lean"
cd "$A"
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
"$LEAN" -o ReachableSquare.olean ReachableSquare.lean
"$LEAN" -Dlinter.unusedSimpArgs=false -o SlitGeometry.olean SlitGeometry.lean
"$LEAN" CubicSmallModels.lean
