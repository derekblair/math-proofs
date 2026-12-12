#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
node geometry_control.js | cmp GEOMETRY.json -
python3 -B row_controls.py | cmp ROWS.log -
python3 -B mixed_controls.py | cmp VERIFIED.log -
printf '%s\n' 'PASS all frozen mixed-trade controls'
if [ "${CHECK_LEAN:-0}" = 1 ]; then lean MixedOverlap.lean; fi
if [ "${CHECK_GEOMETRY:-0}" = 1 ]; then python3 -B independent_geometry.py; fi
