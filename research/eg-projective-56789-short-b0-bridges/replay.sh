#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
for p in reduction exclusion; do (
    cd "$p"
    sha256sum -c MANIFEST.sha256
    out="$(mktemp)"
    trap 'rm -f "$out"' EXIT HUP INT TERM
    sh check.sh >"$out"
    diff -u REPLAY.log "$out"
); done
echo PROJECTIVE-MAX9-ALL-SHORT-B0-BRIDGES-CLOSED
