#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for s in outer bridge; do (cd "$s"; sha256sum -c SOURCE.sha256); done
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
{ node outer/finite.js; python3 outer/tail.py; python3 outer/small9-11.py; } >"$d/outer"
{ node bridge/bridge.js; python3 bridge/small12-moving.py; } >"$d/bridge"
node rank-two-control.js >"$d/rank-two"
diff -u outer/REPLAY.log "$d/outer"
diff -u bridge/REPLAY.log "$d/bridge"
diff -u RANK-TWO.log "$d/rank-two"
echo ERDOS1160-COFACTOR5-FULL-REPLAY-PASS
