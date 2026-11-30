#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
sha256sum -c SOURCE.sha256
: "${MATHLIB_ROOT:?Point at the pinned Mathlib checkout with compiled imports; put Lean/lake 4.27.0 on PATH}"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT HUP INT TERM
python3 check.py >"$out/VERIFY.log"
(cd "$MATHLIB_ROOT" && lake env lean -j1 "$src/Compile.lean") >"$out/LEAN.log"
cmp VERIFY.log "$out/VERIFY.log"
cmp LEAN.log "$out/LEAN.log"
cat "$out/VERIFY.log" "$out/LEAN.log"
