#!/bin/sh
set -eu
cd "$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)"
sha256sum -c SOURCE.sha256
node rim-apex-k5-spasm-check.js
python3 witness-audit.py
