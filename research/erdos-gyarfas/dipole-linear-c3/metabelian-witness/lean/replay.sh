#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
o=$(mktemp)
trap 'rm -f "$o"' EXIT
"${LEAN:-lean}" DipoleFlow.lean > "$o"
cmp AUDIT.log "$o"
cat "$o"
