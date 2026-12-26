#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp -d); trap 'rm -rf "$w"' EXIT
python3 score-anchor.py >"$w/score"
grep -qx D18-N28-SCORE-ANCHOR-EXTENSION-PASS "$w/score"
node high-shell.js >"$w/shell"
for n in 7 8; do N=$n node small-direct.js; done
for n in 9 10; do N=$n node small-adaptive.js; done
python3 orbit-audit.py >"$w/orbits1" &
p1=$!
python3 orbit-literal-cross.py >"$w/orbits2" &
p2=$!
wait "$p1"; wait "$p2"
diff -u orbit-audit.log "$w/orbits1"
diff -u orbit-literal-cross.log "$w/orbits2"
echo D18-N28-INWARD-AND-CENSES-PASS
