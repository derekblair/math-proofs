#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cp -- *.lean "$w/"
export LEAN_PATH="$w${LEAN_PATH:+:$LEAN_PATH}"
cd "$w"
for m in ClearLowest WordTableSpec WordTableLoop WordTableByteLoop WordMoveRead; do
  "${LEAN_BIN:-lean}" -j1 -o "$m.olean" "$m.lean"
done
