#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify_handcuff.py
python3 verify_theta.py
f=$(mktemp)
trap 'rm -f "$f"' EXIT
python3 check_remaining.py "${1:-../census/RESIDUAL.log}" "${2:-../weak-theta}" > "$f"
cmp REMAINING.log "$f"
cat "$f"
