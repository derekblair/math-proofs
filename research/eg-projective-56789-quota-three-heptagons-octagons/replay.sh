#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
for d in fragmented-homogeneous-low one-heptagon-two-octagons only-heptagons-and-octagons; do
  (cd "$d"; sha256sum -c MANIFEST.sha256; bash check.sh >"$tmp"; diff -u REPLAY.log "$tmp")
done
echo ROOT-EG-Q3-B-O-ALL-THREE-PACKETS-PASS
