#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
chart=../slope-two-large-image/chart.json
work=$(mktemp)
trap 'rm -f "$work"' EXIT
python3 verify_small_image.py 2 "$chart" > "$work"
cmp FINAL.log "$work"
cat "$work"
python3 verify_other_odd_period.py 1 2 other-odd-period-1-2.json
python3 verify-invol-two-variable.py 2 invol-two-variable-2-2.json 2
