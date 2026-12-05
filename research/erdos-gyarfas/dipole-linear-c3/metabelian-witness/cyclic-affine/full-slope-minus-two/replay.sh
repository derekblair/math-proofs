#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp)
trap 'rm -f "$work"' EXIT
python3 verify_minus_two.py -2 ../slope-minus-two/chart.json > "$work"
cmp VERIFIED.log "$work"
cat "$work"
