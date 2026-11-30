#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
python3 census.py | cmp REPLAY.log -
cat REPLAY.log
"${LEAN:-lean}" ProjectiveNineBudget.lean
