#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 inventory.py
python3 structural-count.py
python3 windmill-check.py
timeout 90 node group-live-audit.js 8 3 1000
timeout 90 node group-targeted.js 8 3 1500
timeout 90 ./perturb-windmill.sh
if [[ "${1:-}" == --full-controls ]]; then
    timeout 240 node --max-old-space-size=2000 compact-inventory.js 12 3
    timeout 180 node group-exact-bucket.js
    for b in 3 4 5; do timeout 180 node group-two-branch.js "$b"; done
    timeout 100 node size-two-literal-tail.js
fi
