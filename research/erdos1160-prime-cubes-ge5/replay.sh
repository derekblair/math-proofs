#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
node uniform.js
node 125.js
node 343.js
python3 tail.py
python3 mesh.py
printf '%s\n' PETER-PRIME-CUBE-GE5-COLD-PASS
