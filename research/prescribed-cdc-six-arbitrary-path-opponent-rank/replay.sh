#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" OpponentRank.lean | diff -u OPP-LEAN.log -
python3 opponent-control.py | diff -u OPP-CONTROL.log -
python3 path-finder-control.py | diff -u DFS-CONTROL.log -
echo 'Compound opponent marked-path rank and DFS verified'
