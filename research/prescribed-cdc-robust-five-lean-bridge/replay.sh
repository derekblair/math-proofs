#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
src=../prescribed-cdc-robust-five
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
export LEAN_PATH="$w:${LEAN_PATH:-}"
{
  for f in CutSemantics FluxSemantics Tripod ClosureBridge; do
    (cd "$src"; "${LEAN:-lean}" -o "$w/$f.olean" "$f.lean")
  done
  "${LEAN:-lean}" PhysicalBridge.lean
  "${LEAN:-lean}" EnvelopeBridge.lean
} | diff -u LEAN.log -
