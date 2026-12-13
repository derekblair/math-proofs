#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 check.py
M=${MATHLIB_DIR:?Set MATHLIB_DIR to a prebuilt Mathlib checkout at the recorded revision}
export LEAN_PATH=".:$M/.lake/build/lib/lean:$(printf '%s:' "$M"/.lake/packages/*/.lake/build/lib/lean)"
if grep -En '\b(sorry|admit|axiom)\b' *.lean; then exit 8; fi
for f in Radius P4 Glue CycleBridge Packing LayerPack BallLedger Delete P4Edge BoundArithmetic Global RamseyBridge Final; do
    "${LEAN_BIN:-lean}" -o "$f.olean" "$f.lean"
done
