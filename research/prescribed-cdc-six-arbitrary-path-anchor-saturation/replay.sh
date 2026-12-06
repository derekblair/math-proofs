#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" AnchorWalk.lean | diff -u ANC-LEAN.log -
python3 anchor-control.py | diff -u ANC-CONTROL.log -
echo 'One-line arbitrary-path anchor saturation verified'
