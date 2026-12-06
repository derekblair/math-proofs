#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp --suffix=.lean)
trap 'rm -f "$tmp"' EXIT
python3 assemble.py "$tmp"
"${LEAN:-lean}" -j1 --stdin < "$tmp"
