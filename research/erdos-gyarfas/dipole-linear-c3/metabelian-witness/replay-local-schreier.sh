#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
sha256sum -c SCHREIER.sha256
python3 verify_local_schreier.py
cd "$tmp"
python3 "$src/local_schreier_fallback.py" 0 8000 > scout.log
cmp "$src/local-schreier-cert.json" local-schreier-cert.json
python3 "$src/verify_local_schreier.py" local-schreier-cert.json
