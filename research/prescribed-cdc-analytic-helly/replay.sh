#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python controls.py | diff -u CONTROL.log -
"${LEAN:-lean}" Parity.lean | diff -u LEAN.log -
