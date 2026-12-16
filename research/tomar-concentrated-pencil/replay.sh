#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node pencil_control.js | diff -u PENCIL-CONTROL.log -
python3 dimension_census.py | diff -u DIMENSION-CENSUS.log -
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then "${LEAN_BIN:-lean}" DimensionCensus.lean | diff -u DIMENSION-LEAN.log -; fi
