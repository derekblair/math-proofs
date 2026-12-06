#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
"${LEAN_BIN:-lean}" -j1 Structural.lean | diff -u LEAN.log -
node verify.js | diff -u CONTROLS.log -
