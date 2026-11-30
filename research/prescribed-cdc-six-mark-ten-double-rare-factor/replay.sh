#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
export PYTHONDONTWRITEBYTECODE=1
python3 factor.py
python3 rank_symmetry.py
python3 rare_cuts.py
"${LEAN:-lean}" DoubleRare.lean
