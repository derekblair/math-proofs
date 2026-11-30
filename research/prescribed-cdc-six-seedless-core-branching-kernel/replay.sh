#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
"${LEAN:-lean}" PalettePath.lean | diff -u PALETTE-LEAN.log -
"${LEAN:-lean}" ScalarSupport.lean | diff -u SCALAR-LEAN.log -
export PYTHONDONTWRITEBYTECODE=1
python3 seedless_control.py | diff -u SEEDLESS-CONTROL.log -
python3 block-control.py | diff -u BLOCK-CONTROL.log -
python3 corridor-control.py | diff -u CORRIDOR-CONTROL.log -
echo 'Seedless marked-tree branching and corridor kernel verified'
