#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
"${LEAN:-lean}" ZeroShaft.lean
python3 audit.py
python3 stencils.py
