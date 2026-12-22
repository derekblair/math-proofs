#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${LEAN_BIN:-lean}" Numeric.lean
python3 replay.py
