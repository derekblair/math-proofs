#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" Pumping.lean | diff -u PUMPING-LEAN.log -
export PYTHONDONTWRITEBYTECODE=1
python3 pumping-control.py | diff -u PUMPING-CONTROL.log -
python3 cap-witness-search.py | diff -u CAP-WITNESS.log -
echo 'Exact colour-cut corridor pumping and complete six-mark kernel verified'
