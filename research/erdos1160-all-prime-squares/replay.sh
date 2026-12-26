#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
sha256sum -c SOURCE.sha256
(cd cofactor49; bash replay.sh)
sha256sum -c UNIFORM-SOURCE.sha256
node finite.js
python3 tail.py
python3 mesh.py
printf '%s\n' PETER-UNIFORM-ODD-PRIME-SQUARES-COLD-PASS
