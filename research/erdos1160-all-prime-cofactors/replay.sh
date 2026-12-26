#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
{ node finite.js; python3 tail.py; } >"$d/actual"
diff -u REPLAY.log "$d/actual"
echo ERDOS1160-ALL-ODD-PRIME-COFACTORS-EXACT-REPLAY-PASS
