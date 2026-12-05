#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" ScalarCut.lean
python3 check.py
echo 'EXACT SCALAR CUT RECOVERY REPLAY COMPLETE'
