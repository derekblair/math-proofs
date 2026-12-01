#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certified-scope.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' be62540420dd2aa508707b78ce77520f87aaca126040efbb9b980f957bcc1065 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md verify.py orderkey.py audit.py VERIFY-FULL.log ORDER-AUDIT.log; do cmp "$p/$f" "$f"; done
sh check.sh
