#!/bin/sh
set -eu
p=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
cd "$p"; sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cp PROOF.md ANTI32.log ANTIDIRECTED-M32-MISSING.json CLASSIFY.log adaptive15.js anti32.js classify.py "$d/"
cp SEALED.sha256 "$d/SOURCE.sha256"
base64 -d b9-capsule.tar.gz.b64 >"$d/Peter-Sumner-B9-Host15-Nonpure.tar.gz"
cp replay.sh "$d/"
cd "$d"
bash replay.sh --deep
t=$(mktemp -d "$d/aux.XXXXXX")
tar -xzf Peter-Sumner-B9-Host15-Nonpure.tar.gz -C "$t"
cd "$t"/*
sha256sum -c SOURCE.sha256
python3 verify.py
