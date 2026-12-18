#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" Fixture.lean
python3 fixture.py
python3 cycle_bridge.py
python3 cycle_audit.py
