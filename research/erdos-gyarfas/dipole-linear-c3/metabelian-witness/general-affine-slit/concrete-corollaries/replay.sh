#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?pass the built cubic base directory}" && pwd)
general=$(cd "${2:?pass the built general affine overlay directory}" && pwd)
cd "$here"
sha256sum -c SHA256SUMS
(cd "$general";sha256sum -c "$here/GENERAL-SOURCE-SHA256SUMS")
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
export LEAN_PATH=".:$general:$base:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
for m in LaurentOdd LaurentUnipotent LaurentIntegralShear; do
 "$LEAN" -o "$m.olean" "$m.lean"
done
