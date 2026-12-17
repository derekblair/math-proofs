#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
for p in check.py verify_mixed.py check_one_side.py check_pairing.py; do python3 "$p"; done | diff -u EXPECTED.log -
