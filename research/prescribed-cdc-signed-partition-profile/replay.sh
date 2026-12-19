#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B weighted_dp.py | diff -u CONTROL.log -
echo PASS
