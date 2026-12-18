#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for s in five-mod-eight large-prime; do (cd "$s"; sha256sum -c SOURCE.sha256); done
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
{ node five-mod-eight/finite.js; python3 five-mod-eight/tail.py; } >"$d/five"
python3 large-prime/control.py >"$d/large"
diff -u five-mod-eight/REPLAY.log "$d/five"
diff -u large-prime/REPLAY.log "$d/large"
echo ERDOS1160-PRIME-COVERAGE-EXACT-REPLAY-PASS
