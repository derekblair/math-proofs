#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 classify.py | diff - CLASSIFY.log
test "$(cat ANTIDIRECTED-M32-MISSING.json)" = '[]'
if [ "${1:-}" = "--deep" ]; then
  node anti32.js | diff - ANTI32.log
  test "$(cat ANTIDIRECTED-M32-MISSING.json)" = '[]'
fi
echo "ORDER26-D18-POSITIVE-SCOPED-REPLAY-PASS"
