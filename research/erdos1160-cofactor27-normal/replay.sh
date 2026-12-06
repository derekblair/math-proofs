#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
python3 small.py
node exact.js
node finite.js
python3 tail.py
python3 mesh.py
printf '%s\n' PETER-NORMAL27-COLD-PASS
