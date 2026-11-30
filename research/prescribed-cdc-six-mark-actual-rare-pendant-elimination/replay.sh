#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 pendant_proof.py "$@"
for f in Profile OrdinaryRank; do "${LEAN:-lean}" "$f.lean"; done
