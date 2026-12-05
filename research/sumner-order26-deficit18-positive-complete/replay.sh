#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 PREVIOUS-classify.py | diff - PREVIOUS-CLASSIFY.log
python3 check.py
if [ "${1:-}" = "--legacy" ]; then
 python3 LEGACY-LOW/host49-low-score.py | node LEGACY-LOW/host49-low-core.js
fi
