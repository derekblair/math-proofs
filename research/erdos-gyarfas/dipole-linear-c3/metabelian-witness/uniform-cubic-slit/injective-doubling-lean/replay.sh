#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?pass directory containing the checked base sources and oleans}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
(cd "$base"; sha256sum -c "$here/BASE-SOURCE-SHA256SUMS"; python3 "$here/emit_injective.py") | tail -n +8 > emitted.tmp
cmp emitted.tmp CubicNoTwoTorsionFinal.lean
rm emitted.tmp
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
export LEAN_PATH=".:$base${EXTRA_LEAN_PATH:+:$EXTRA_LEAN_PATH}:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
"$LEAN" -o CubicInjectiveQuotient.olean CubicInjectiveQuotient.lean
"$LEAN" CubicNoTwoTorsionFinal.lean
python3 verify_ladder.py
