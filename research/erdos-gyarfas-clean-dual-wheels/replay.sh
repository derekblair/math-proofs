#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 check.py
python3 check-heptagonal.py
"${LEAN:-lean}" CleanWheelCharge.lean
"${LEAN:-lean}" Upper596.lean
