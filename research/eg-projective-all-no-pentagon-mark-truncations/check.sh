#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
for f in check-palette.py check-triangle-free.py collars.py k5-incidence.py k5-embed.py k5-patch.py; do
 python3 "$f"
done
