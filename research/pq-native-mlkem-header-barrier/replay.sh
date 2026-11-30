#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
o="$(mktemp)"; trap 'rm -f "$o"' EXIT
{
python3 -B check.py
"${LEAN_BIN:-lean}" --stdin <NativeHeaderBounds.lean
"${LEAN_BIN:-lean}" --stdin <NativeTargetCodec.lean
} >"$o"
diff -u VERIFY.log "$o"
cat "$o"
