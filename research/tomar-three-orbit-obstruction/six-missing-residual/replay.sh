#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 plan.py | diff -u PLAN.log -
python3 orbits.py | diff -u ORBITS.log -
python3 six_controls.py | diff -u CONTROL.log -
if [[ "${CHECK_LEAN:-0}" == 1 ]]; then
  lean SixRepresentatives.lean | diff -u REPS.log -
  lean SixCount.lean | diff -u COUNT.log -
  lean Forced.lean
  lean BinaryTrade.lean
fi
