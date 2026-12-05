#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' 6f96cd4954afadc34ba920c085f1f42ea8cb7fdaec93993fc394f7e182e3b8ca "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
sha256sum -c SOURCE.sha256
for f in PROOF.md headpair.py ACCEPTED.ndjson REPLAY.log; do cmp "$p/$f" "$f"; done
python3 -I -B headpair.py inputs accepted-fresh.ndjson > replay-fresh.log
diff -u REPLAY.log replay-fresh.log
cmp ACCEPTED.ndjson accepted-fresh.ndjson
cat replay-fresh.log
