#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' d33397c496dbe31f2f9cabb21c92ad57ae1233b838ae74485adff7f772be0fe6 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md portal.py RESULTS.ndjson REPLAY.log; do cmp "$p/$f" "$f"; done
sh replay.sh
