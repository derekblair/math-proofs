#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 verify_new.py AFFINE.json "$@"
for f in BoundaryRank NewBoundary; do "${LEAN:-lean}" "$f.lean"; done
