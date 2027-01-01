#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B c8.py |cmp VERIFY-PORTABLE.log -
python3 -B matrix_controls.py |cmp MATRIX.log -
printf '%s\n' 'PASS frozen exact C8 counts and paired contractions'
