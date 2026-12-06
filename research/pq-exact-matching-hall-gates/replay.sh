#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 check.py | diff -u VERIFY.log -
L="${LEAN_BIN:-lean}"
{
 "$L" --version
 sha256sum < ExactRookHall.lean
 "$L" -j1 --stdin < ExactRookHall.lean
 printf 'EXIT=0\n'
} | diff -u LEAN.log -
