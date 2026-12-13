#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
S=$PWD
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python3 -B locality.py > "$T/python.log"
diff -u <(sed -n '2,5p' CONTROL.log) "$T/python.log"
B=${PETER_MATH_TOOLCHAIN:-/workspace/shared/peter-math-toolchain}
M=${MATHLIB_DIR:-$B/mathlib4}
export PATH="${LEAN_BIN_DIR:-$B/lean-4.27.0-linux/bin}:$PATH"
(
  cd "$M"
  lake env lean -j1 --root="$S" "$S/ProtectedWriteLocality.lean"
) > "$T/lean.log"
diff -u <(sed -n '9,13p' CONTROL.log) "$T/lean.log"
cat "$T/python.log" "$T/lean.log"
