#!/usr/bin/env bash
# Build the Lean formalization of the two-atom barrier (math-proofs PR #343).
#
# Usage:
#   MATHLIB_PACKAGES=<dir> [LEAN=<lean binary>] ./build-lean.sh [OUT_DIR]
#
# MATHLIB_PACKAGES is a `.lake/packages` directory holding built oleans for the
# Mathlib pinned in lean/lakefile.lean (56a005855ea17e0b0958f73ec801ae140b0a1679,
# toolchain leanprover/lean4:v4.35.0), for example lean/.lake/packages after
# `lake exe cache get` in lean/. Mathlib is not rebuilt. LEAN is a command name
# or an absolute path (default: lean). Oleans for these modules go to OUT_DIR
# (default: a fresh temporary directory). Every module is built with --trust=0
# and warnings as errors; the last one prints the axioms.
set -euo pipefail
: "${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES to a .lake/packages directory with built Mathlib}"
LEAN="${LEAN:-lean}"
here="$(cd "$(dirname "$0")" && pwd)"
pkgs="$(cd "$MATHLIB_PACKAGES" && pwd)"
out="${1:-$(mktemp -d)}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
LEAN_PATH="$(ls -d "$pkgs"/*/.lake/build/lib/lean | sort | paste -sd:):$out"
export LEAN_PATH
cd "$here"
for m in TwoAtomDefs TwoAtomData TwoAtomAnalytic TwoAtomCert TwoAtomBarrier; do
  echo "== $m"
  "$LEAN" --trust=0 -DwarningAsError=true -o "$out/$m.olean" "$m.lean"
done
echo "== all modules built into $out"
