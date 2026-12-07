#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256 >&2
python3 cubefull-toric-menu-controls.py | diff -u CONTROL.log -
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u cubefull-toric-menu-dispatch.py | diff -u DISPATCH.log -
if [[ ${1:-} == --both ]]; then
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u cubefull-toric-column-cap-dispatch.py | diff -u SINGLE-DISPATCH.log -
fi
