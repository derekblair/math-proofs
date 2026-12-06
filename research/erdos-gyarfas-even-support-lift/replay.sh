#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
if [[ $# != 1 ]]; then echo 'usage: bash replay.sh /path/to/nauty-geng' >&2; exit 2; fi
python3 verify.py "$1" | diff -u REPLAY.log -
python3 prefix.py "$1" | diff -u PREFIX.log -
python3 owner-width.py "$1" | diff -u WIDTH14.log -
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then lean WidthArithmetic.lean; fi
