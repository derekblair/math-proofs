#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -B tensor.py |cmp TENSOR.log -
python3 -I width.py 4 5 6 7 8 |cmp WIDTH.log -
python3 -B c7.py |cmp C7.log -
printf '%s\n' 'PASS frozen boundary tensor and true C7 controls'
