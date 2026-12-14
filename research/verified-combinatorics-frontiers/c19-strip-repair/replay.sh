#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
sha256sum -c MANIFEST.sha256
PYTHONOPTIMIZE=0 PYTHONDONTWRITEBYTECODE=1 python3 check.py | diff - PROOF-EXACT.log
echo 'fresh C19 wide strip repair exact 200 PASS'
