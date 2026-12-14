#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
both=$(cd "${1:?freshly source-built double-commuting directory}" && pwd)
gen=$(cd "${2:?freshly source-built general affine slit overlay directory}" && pwd)
cub=$(cd "${3:?freshly source-built cubic base directory}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
(cd "$both"; sha256sum -c "$here/TWO-BRIDGE-SOURCE-SHA256SUMS")
(cd "$gen"; sha256sum -c "$here/GENERAL-SOURCE-SHA256SUMS")
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
export LEAN_PATH=".:$gen:$cub:$both:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
"$LEAN" -o BridgeFullAffine.olean BridgeFullAffine.lean
