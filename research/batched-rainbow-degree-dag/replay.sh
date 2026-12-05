#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
packet=$PWD
sha256sum -c SOURCE.sha256
d=$(mktemp -d)
trap 'rm -rf -- "$d"' EXIT
cat DATA/archive-*.txt | base64 -d >"$d/source.tar.gz"
cd "$d"
sha256sum -c "$packet/ARCHIVE.sha256"
tar -xzf source.tar.gz --no-same-owner --no-same-permissions
for f in PROOF.md batch.cpp synthetic.py BENCHMARK.log; do cmp "$f" "$packet/$f"; done
sh replay.sh
