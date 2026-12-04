#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c WITNESS.sha256 >&2
tape=$(mktemp)
trap 'rm -f "$tape"' EXIT
cat witness-0[0-7].b64 > "$tape"
test "$(sha256sum "$tape" | cut -d' ' -f1)" = d4bd4078a0c9f8dc4988efac14495fea507eca2790612d2b1102436d637406a5
python3 solver-free.py "$tape" | diff -u DISPATCH.log -
