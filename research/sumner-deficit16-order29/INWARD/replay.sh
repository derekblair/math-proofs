#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
node prior.js > "$t/prior.log"
cmp "$t/prior.log" PRIOR.log
python3 audit.py > "$t/audit.log"
cmp "$t/audit.log" AUDIT.log
cat "$t/audit.log"
printf '%s\n' SUMNER-DEFICIT16-ORDER29-INWARD-EXACT-PASS
