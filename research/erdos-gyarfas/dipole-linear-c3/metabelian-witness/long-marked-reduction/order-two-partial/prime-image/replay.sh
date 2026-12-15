#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 verify_cyclotomic.py "${1:-../verify_slit.py}"
w=$(mktemp)
trap 'rm -f "$w"' EXIT
for l in 1 2 3; do python3 check_b2_prime.py 5 "$l"; done >"$w"
for l in 1 2 3 4 5; do python3 check_b2_prime.py 7 "$l"; done >>"$w"
cmp CONTROL.log "$w"
tail -2 "$w"
