#!/bin/sh
set -eu
cd "$(dirname "$0")"
"${LEAN_BIN:-lean}" Safety.lean
python3 check.py
