#!/bin/sh
set -eu
visible="PROOF.md SIX-PROOF.md ORDER-THEOREM.md verify6.py verify7.py maskrank.py residual.py score.py RANK.log VERIFIED.log VERIFIED-COMBINED.log"
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' 63d5feab24d522da513fc2884de4b1180d1a32e3580adfd62227b4697c41644a "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in $visible; do cmp "$p/$f" "$f"; done
sh check.sh
