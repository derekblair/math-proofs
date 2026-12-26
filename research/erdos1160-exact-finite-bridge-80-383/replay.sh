#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
o=../erdos1160-near-dyadic-uniform-marked-demand/REPLAY.log
node high-defect/control.js > "$d/high"
diff -u high-defect/REPLAY.log "$d/high"
node control.js "$o" > "$d/bridge"
diff -u REPLAY.log "$d/bridge"
echo ERDOS1160-EXACT-BRIDGE80-PASS
