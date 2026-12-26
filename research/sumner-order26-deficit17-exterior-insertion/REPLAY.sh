#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
cd "$p"
sha256sum -c SOURCE.sha256
base64 -d certificate.tar.gz.b64 > "$stage/bundle.tar.gz"
printf '%s  %s\n' 1cd6e4f1412abe23f2376e798962459d4a8bb65faeb240254f8abf4c80cc8b3d "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md REPLAY.log FORWARD.ndjson HEAVY.ndjson RESIDUE.ndjson forward.py negative.py residue.py; do cmp "$p/$f" "$f"; done
bash replay.sh
