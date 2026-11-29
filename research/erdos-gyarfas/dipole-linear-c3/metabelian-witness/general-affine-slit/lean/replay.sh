#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?pass the freshly source-built cubic base directory}" && pwd)
ext=$(cd "${2:?pass the injective-doubling cubic overlay source directory}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
(cd "$base"; sha256sum -c "$here/CUBIC-BASE-SOURCE-SHA256SUMS")
(cd "$ext"; sha256sum -c "$here/CUBIC-NO-TWO-SOURCE-SHA256SUMS")
python3 verify.py > replay-exact.tmp
cmp EXACT-CONTROLS.log replay-exact.tmp
rm replay-exact.tmp
for pair in emit_laurent.py:LaurentTape.lean emit_ratio_general.py:LaurentRatio.lean emit_filter.py:LaurentFilter.lean emit_third.py:LaurentThirdEquations.lean emit_split.py:LaurentSplit.lean emit_equal.py:LaurentEqualActual.lean; do
    python3 "${pair%:*}" > emitted.tmp
    cmp emitted.tmp "${pair#*:}"
done
rm emitted.tmp
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
"$LEAN" --version
export LEAN_PATH=".:$base:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
cp "$ext"/Cubic{InjectiveQuotient,NoTwoTorsionFinal}.lean .
"$LEAN" -o CubicInjectiveQuotient.olean CubicInjectiveQuotient.lean
"$LEAN" -o CubicNoTwoTorsionFinal.olean CubicNoTwoTorsionFinal.lean
for m in LaurentSupport LaurentBudget LaurentTape LaurentRatio LaurentRatioActual LaurentFilter LaurentThirdEquations LaurentRectangle LaurentThirdImage LaurentSelect LaurentSplit LaurentLarge LaurentEqualActual LaurentTriple LaurentFinal; do
 "$LEAN" -Dlinter.unusedSimpArgs=false -o "$m.olean" "$m.lean"
done
