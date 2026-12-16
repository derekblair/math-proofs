#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B control.py | diff -u CONTROL.log -
"${LEAN_BIN:-lean}" ThreeAffine.lean | diff -u LEAN.log -
echo PASS
