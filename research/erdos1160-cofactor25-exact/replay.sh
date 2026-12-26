#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
python3 catalogue-signature.py
node small.js
node finite.js
python3 tail.py
python3 mesh.py
printf '%s\n' PETER-COFACTOR25-FULL-COLD-PASS
