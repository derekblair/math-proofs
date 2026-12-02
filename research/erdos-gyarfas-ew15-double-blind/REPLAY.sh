#!/bin/sh
set -eu
sha=eda6c2cba1687abe1683713feab2c46d35c1c04c519aded598020f38fc918bcd
files="PROOF.md ORDER-THEOREM.md verifydouble.py maskaudit.py rankcheck.py score.py VERIFIED.log MASK-AUDIT.log RANK.log"
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' "$sha" "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in $files; do cmp "$p/$f" "$f"; done
sh check.sh
