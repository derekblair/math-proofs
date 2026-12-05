#!/usr/bin/env bash
set -euo pipefail
d=$(cd "$(dirname "$0")" && pwd)
cd "$d"
sha256sum -c SOURCE.sha256
python3 check.py
"${LEAN:-lean}" -j1 Endpoint.lean
