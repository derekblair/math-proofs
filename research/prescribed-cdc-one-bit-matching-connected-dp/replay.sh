#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B verify.py | diff -u MATCHING.log -
python3 -B connected_dp.py | diff -u CONNECTED.log -
python3 -B forced_control.py | diff -u FORCED.log -
echo PASS
