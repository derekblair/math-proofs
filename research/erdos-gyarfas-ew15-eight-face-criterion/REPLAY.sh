#!/bin/sh
set -eu
visible="PROOF.md SOURCE-SEVEN-PROOF.md free_scan.py shape_scan.py verify_transport.py FREE.log SHAPE.log TRANSPORT.log"
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/certificate.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' 1a85df5dc800a24c136f719798c51f38122cfa8fb189fec80e71ea63fe6d48a2 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in $visible; do cmp "$p/$f" "$f"; done
sh check.sh
