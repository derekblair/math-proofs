#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
R="$PWD"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
export LEAN="${LEAN:-lean}"
export MATHLIB_ROOT="$(cd "${MATHLIB_ROOT:?set MATHLIB_ROOT to a built Mathlib checkout}" && pwd)"
mkdir -p "$W/overlay"
cp "$R"/{Gram,Cliques,Bridge,Defects}.lean "$R"/build_mathlib_overlay.py "$W"/
cd "$W"
B="$MATHLIB_ROOT/.lake/build/lib/lean"
cp -asn "$B"/. overlay/
python3 build_mathlib_overlay.py Mathlib.Data.Matrix.Mul Mathlib.Tactic.NoncommRing Mathlib.Data.Finset.Card Mathlib.Algebra.Order.BigOperators.Group.Finset
PKG=$(find "$MATHLIB_ROOT/.lake/packages" -path '*/.lake/build/lib/lean' -type d | paste -sd:)
export LEAN_PATH="$W:$W/overlay:$PKG"
for x in Gram Cliques Bridge Defects;do
 "$LEAN" -o "$x.olean" "$x.lean"
done
