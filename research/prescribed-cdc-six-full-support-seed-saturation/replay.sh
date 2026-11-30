#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" FullSeed.lean
python3 audit.py
