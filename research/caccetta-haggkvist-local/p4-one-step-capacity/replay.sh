#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 replay.py
python3 quad_region.py
python3 path_boundary.py
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then lean OneStep.lean | diff -u lean.log -; fi
