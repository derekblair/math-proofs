#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 transfer.py
for f in RareShaft Cuts; do "${LEAN:-lean}" "$f.lean"; done
"${LEAN:-lean}" RareNonzero.lean
"${LEAN:-lean}" RarePendant.lean
