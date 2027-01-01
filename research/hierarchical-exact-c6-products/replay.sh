#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
{ python3 -B replay.py; python3 -I adjugate.py; } | cmp VERIFY.log -
printf '%s\n' 'PASS frozen hierarchical C6 powers and quotient replay'
