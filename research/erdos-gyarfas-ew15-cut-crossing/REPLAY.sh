#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/benchmark.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' 8de57678aca716a7bc42efffe20624f27fe15b84791c727b0b01dd5b24588524 "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md benchmark.py control.py weld_crossing.py; do cmp "$p/$f" "$f"; done
sh check.sh
