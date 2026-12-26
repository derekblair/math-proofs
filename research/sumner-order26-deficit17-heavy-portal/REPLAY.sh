#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
cd "$p"
sha256sum -c SOURCE.sha256
base64 -d certificate.tar.gz.b64 > "$stage/bundle.tar.gz"
printf '%s  %s\n' 74963252b420d942dc03f3638691308e371827533b809a33852601e470ee22af "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md heavy.py RESULTS.ndjson REPLAY.log; do cmp "$p/$f" "$f"; done
bash replay.sh
