#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
L="${LEAN_BIN:-lean}"
sha256sum -c SOURCE.sha256
{ python3 -B check.py; "$L" --version; "$L" -j1 --stdin <ResetTiles.lean; } |
  diff -u <(sed '1d;$d' CONTROL.log) -
cd interval-caps
{ python3 -B interval_check.py; "$L" --version; "$L" -j1 --stdin <IntervalCaps.lean; } |
  diff -u <(sed '1d;$d' CONTROL.log) -
