#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c PINNED-INPUTS.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
python3 receivers.py ../erdos1160-near-dyadic-uniform-marked-demand/control.py ../erdos1160-near-dyadic-full-39/normal-residual.py > "$d/receivers"
diff -u RECEIVERS.log "$d/receivers"
node control.js "$d/receivers" > "$d/joint"
diff -u REPLAY.log "$d/joint"
echo ERDOS1160-46-54-COLD-COMPOSITE-PASS
