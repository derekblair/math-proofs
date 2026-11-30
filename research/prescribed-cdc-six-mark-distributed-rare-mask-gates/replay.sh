#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 transfer.py
python3 controls.py
python3 guided.py
"${LEAN:-lean}" Mask.lean
