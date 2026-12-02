#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT HUP INT TERM
base64 -d "$p/benchmark.tar.gz.b64" > "$stage/bundle.tar.gz"
printf '%s  %s\n' e84488e9d7358c3a6ffaf1f11c10f8a501cfdf2c40388d1a0fddf4ff146e07fb "$stage/bundle.tar.gz" | sha256sum -c -
tar -xzf "$stage/bundle.tar.gz" -C "$stage" --strip-components=1
cd "$stage"
for f in PROOF.md minor.py weld_minor.py benchmark.py BENCH.log; do cmp "$p/$f" "$f"; done
sh check.sh
