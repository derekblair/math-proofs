#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp *.py *.lean *.json *.log "$scratch/"
cd "$scratch"
python3 -B resolve.py | diff -u RESOLVE.log -
python3 -B independent.py | diff -u INDEP.log -
python3 -B terminal.py
if [[ "${CHECK_AXES:-0}" = 1 ]]; then python3 -B axis_audit.py | diff -u AXIS.log -; fi
if [[ "${CHECK_LEAN:-0}" = 1 ]]; then
  lean Structure.lean | diff -u STRUCTURE.log -
  lean Bijection.lean | diff -u BIJECTION.log -
  lean Terminal.lean | diff -u TERMINAL.log -
fi
echo 'Exact split-pencil replay passed'
