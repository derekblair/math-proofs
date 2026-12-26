#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
node gamma-audit.js > "$w/gamma.log"
diff -u GAMMA-REFERENCE.txt "$w/gamma.log"
cat "$w/gamma.log"
if [ "$#" -gt 0 ]; then
  project=$(cd "$1" && pwd)
  test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
  lean=${LEAN:-lean}
  "$lean" --version | grep -F 'version 4.34.1'
  sha256sum -c LEAN-SOURCES.sha256
  cp ./*.lean "$w/"
  cd "$w"
  export LEAN_PATH="$w:$(printf '%s:' "$project"/.lake/packages/*/.lake/build/lib/lean)"
  "$lean" -o HeartArithmetic.olean HeartArithmetic.lean
  "$lean" -o GammaAccounting.olean GammaAccounting.lean
  "$lean" AuditHeart.lean
  "$lean" AuditGammaAccounting.lean
fi
