#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for s in tower finite tail; do (cd "$s"; sha256sum -c SOURCE.sha256); done
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
node tower/control.js >"$d/tower"
node finite/control.js >"$d/finite"
node root-finite-control.js >"$d/root-finite"
node root-high-control.js >"$d/root-high"
python3 tail/small-c.py >"$d/small-c"
diff -u tail/SMALL-C.log "$d/small-c"
python3 tail/tail-control.py >"$d/tail"
diff -u tower/REPLAY.log "$d/tower"
diff -u finite/REPLAY.log "$d/finite"
diff -u root-finite-REPLAY.log "$d/root-finite"
diff -u root-high-REPLAY.log "$d/root-high"
diff -u tail/REPLAY.log "$d/tail"
echo ERDOS1160-COFACTOR7-EXACT-REPLAY-PASS
