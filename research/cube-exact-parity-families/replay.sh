#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN:=lean}"
sha256sum -c SHA256SUMS
python3 -c 'import sys; sys.exit(not __debug__)'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 replay_63_67.py "$work/CONTROL.json" | cmp - CONTROL-VERIFIED.txt
cmp "$work/CONTROL.json" CONTROL.json
python3 replay_hamming_51_79.py "$work/HAMMING-CONTROL.json" | cmp - HAMMING-VERIFIED.txt
cmp "$work/HAMMING-CONTROL.json" HAMMING-CONTROL.json
"$LEAN" FourWayControl.lean | cmp - LEAN-FOUR-VERIFIED.txt
"$LEAN" OddSquareFamilyBitsets.lean | cmp - LEAN-BITSET-VERIFIED.txt
