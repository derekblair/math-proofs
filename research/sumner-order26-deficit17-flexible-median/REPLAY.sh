#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
cd "$p"
sha256sum -c SOURCE.sha256
base64 -d certificate.tar.gz.b64 > "$stage/bundle.tar.gz"
printf '%s  %s\n' 082c3b347353266587b88d9b436ef1f8998e7651b9951950deb233fc2f6464d1 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md REPLAY.log FLEX.ndjson RESIDUE.ndjson flex.py forward-control.py residue.py; do cmp "$p/$f" "$f"; done
bash replay.sh
