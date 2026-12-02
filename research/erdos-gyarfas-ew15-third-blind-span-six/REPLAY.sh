#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certified-scope.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' fe3f85a7df98027ffdf36a47eb9e7235e27fc6335999839c1eb7012b0ec276c0 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md ORDER-THEOREM.md verify2.py score.py orderkey.py VERIFIED03.log SCORE.log; do cmp "$p/$f" "$f"; done
sh check.sh
if [ "${1:-}" = '--score' ]; then
  python3 -B score.py > replay-score.log
  diff -u SCORE.log replay-score.log
fi
