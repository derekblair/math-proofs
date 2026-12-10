#!/usr/bin/env bash
set -euo pipefail
data="$(realpath "$1")"
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 -c 'import sys; sys.exit(not __debug__)'
python3 verify_anchor.py
python3 verify_mod4.py
: "${CADICAL:=cadical}"
: "${CXX:=c++}"
: "${JOBS:=6}"
: "${CHECK_REFERENCE_HASHES:=1}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
bash replay-census.sh "$data"
"$CXX" -O3 -std=c++20 fast_rup.cc -o "$work/fast_rup"
python3 replay_fixed.py "$(command -v "$CADICAL")" "$work/fast_rup" representatives.txt "$work/output" --mode exact --jobs "$JOBS" --discard-traces
if [[ "$CHECK_REFERENCE_HASHES" == 1 ]]; then
  cmp "$work/output/MANIFEST.sha256" CERTIFICATE-SHA256SUMS
fi
