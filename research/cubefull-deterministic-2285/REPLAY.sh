#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c LOCAL.sha256
python3 control.py | diff -u LOCAL.log -
python3 control_gap.py
python3 solver-free.py witness-gated-2285.json.gz | diff -u REPLAY-2285.log -
