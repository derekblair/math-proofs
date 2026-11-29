#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
work=$(mktemp)
trap 'rm -f "$work"' EXIT
python3 verify_small_image.py 2 band-large-image.json > "$work"
cmp SMALL.log "$work"
cat "$work"
python3 verify_band.py 1 band-affine-odd-1-2.json
