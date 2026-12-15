#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify.py
for pair in emit_bridge.py:BridgeRectangle.lean emit_three.py:BridgeMoving.lean emit_near.py:BridgeNear.lean emit_far.py:BridgeFar.lean; do
 python3 "${pair%:*}" > emitted.tmp
 cmp emitted.tmp "${pair#*:}"
done
rm emitted.tmp
P=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
D=${MATHLIB_DIR:-$P/mathlib4}
LEAN=${LEAN_BIN:-$P/lean-4.27.0-linux/bin/lean}
"$LEAN" --version
export LEAN_PATH=".:$D/.lake/build/lib/lean$(find "$D/.lake/packages" -path '*/.lake/build/lib/lean' -type d -printf ':%p')"
for m in ReachableSquare PointwiseAffine SlitGeometry FullSlits CubicMonochrome BridgeRectangle BridgeOrbit BridgeMoving BridgeGauge BridgeNear BridgeFar BridgePhase BridgeSameNormalized BridgeRestrict BridgeFinal; do
 "$LEAN" -Dlinter.unusedSimpArgs=false -o "$m.olean" "$m.lean"
done
