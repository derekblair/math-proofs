#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c MANIFEST.sha256
python3 verify.py | diff -u REPLAY.log -
node independent_windows.mjs
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then lean Window.lean; fi
