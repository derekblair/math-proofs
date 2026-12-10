#!/bin/sh
set -eu
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if [ -n "${LEAN_BIN:-}" ]; then
  "$LEAN_BIN" "$HERE/QueryDegree.lean"
else
  (cd "$HERE/.." && lake env lean confirmation-limits/QueryDegree.lean)
fi
python3 "$HERE/verify.py"
