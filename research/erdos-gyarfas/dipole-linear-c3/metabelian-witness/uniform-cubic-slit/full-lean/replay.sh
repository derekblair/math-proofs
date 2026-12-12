#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
"$LEAN" --version
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
for pair in emit_avoid.py:CubicZeroNormAvoid.lean emit_nonzero.py:CubicNonzeroTape.lean nonzero_wrapper.py:CubicNonzeroActual.lean; do
  src=${pair%:*}
  dst=${pair#*:}
  cp "$dst" "$dst.expected"
  python3 "$src"
  cmp "$dst.expected" "$dst"
  rm "$dst.expected"
done
python3 emit_ratio.py > emitted.tmp
cmp emitted.tmp CubicRatioTape.lean
python3 emit_five_final.py > emitted.tmp
cmp emitted.tmp CubicFiveActual.lean
rm emitted.tmp
python3 emit_three.py > emitted.tmp
cmp emitted.tmp CubicThreeTapes.lean
python3 emit_small_unequal.py > emitted.tmp
cmp emitted.tmp CubicNonopposite.lean
rm emitted.tmp
for M in ReachableSquare SlitGeometry CubicOrigin CubicDifference CubicProjectionArithmetic CubicZeroNormAvoid CubicZeroNormActual CubicZeroNormOrigin CubicNonzeroCount CubicMonochrome CubicNonzeroTape CubicNonzeroActual CubicMirror CubicLargeActual CubicRatioTape CubicRatioActual CubicBudgetFive CubicFiveActual CubicBudgetTwo CubicNonopposite CubicThreeTapes CubicThreeOpposite CubicThreeActual CubicSmallModels CubicSmallStructure CubicSmallLift CubicSmallTransfer CubicSmallActual CubicZeroAnyImage CubicSlitFinal; do
  "$LEAN" -Dlinter.unusedSimpArgs=false -o "$M.olean" "$M.lean"
done
