#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
packet=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
base64 -d DATA/archive.txt >"$d/source.tar.gz"
cd "$d"
sha256sum -c "$packet/ARCHIVE.sha256"
tar xzf source.tar.gz --no-same-owner --no-same-permissions
for f in PROOF.md portable-spines.cpp FINAL-COLD.log; do cmp "$f" "$packet/$f"; done
sha256sum -c SOURCE.sha256
sha256sum -c REPLAY.sha256
mkdir scratch
TMPDIR="$d/scratch" bash replay.sh "$@"
