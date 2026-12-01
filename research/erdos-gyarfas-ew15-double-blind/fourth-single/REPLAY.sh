#!/bin/sh
set -eu
sha=b28d087ad3ea60cfdcc3a1eeb53c2412f54710890f8faa1973f1a27809e5b763
files="PROOF.md verify2.py score.py VERIFIED118.log SCORE-CANON.log"
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' "$sha" "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in $files; do cmp "$p/$f" "$f"; done
sh check.sh
