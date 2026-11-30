#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" CarryLines.lean | diff -u CARRY-LEAN.log -
python3 carry-control.py | diff -u CONTROL.log -
echo 'Complete two-direction line carry checked'
