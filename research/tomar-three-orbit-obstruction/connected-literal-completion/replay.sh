#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp *.py *.lean *.json *.log "$scratch/"
cd "$scratch"
python3 connected.py | diff -u EXACT.log -
python3 independent.py | diff -u INDEPENDENT.log -
python3 generate_peel.py
python3 generate_controls.py | diff -u WITNESS-PY.log -
python3 generate_terminal.py
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then
  lean ForcedPeel.lean | diff -u PEEL-LEAN.log -
  lean ConnectedWitnesses.lean | diff -u WITNESS-LEAN.log -
  lean Terminal.lean | diff -u TERMINAL.log -
fi
echo 'Connected literal exact replay passed'
