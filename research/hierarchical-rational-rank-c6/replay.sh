#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python3 -I signed_replay.py | cmp VERIFY.log -
printf '%s\n' 'PASS frozen rational-rank injection replay'
