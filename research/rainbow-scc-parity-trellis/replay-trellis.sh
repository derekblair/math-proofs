#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c TRELLIS.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
python3 -B affine.py >"$d/affine"
cmp "$d/affine" REPLAY.log
python3 -B trellis.py >"$d/trellis"
cmp "$d/trellis" TRELLIS.log
cat "$d/trellis"
