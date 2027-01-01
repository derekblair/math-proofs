#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B -I -c 'import runpy, sys; sys.path.insert(0, "."); runpy.run_path("replay.py")'
