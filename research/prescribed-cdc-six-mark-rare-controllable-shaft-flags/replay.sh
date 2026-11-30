#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 flag_checks.py
"${LEAN:-lean}" Flags.lean
