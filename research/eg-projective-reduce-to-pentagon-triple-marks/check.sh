#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
for f in b2-p1-regions.py b2-p1-patch.py h3-p1-regions.py h3-p1-patch.py; do
 python3 "$f"
done
