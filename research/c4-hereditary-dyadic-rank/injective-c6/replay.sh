#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
{ python3 -I replay.py; python3 -B exhaustive.py; } | cmp - VERIFY.log
echo 'PASS frozen true C6 controls'
