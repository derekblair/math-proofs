#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 support_census.py >"$tmp/SUPPORT-CENSUS.log"
python3 skeleton_census.py >"$tmp/SKELETON-CENSUS.log"
for f in SUPPORT-CENSUS.log SKELETON-CENSUS.log; do cmp "$f" "$tmp/$f";done
head -1 SUPPORT-CENSUS.log
tail -1 SKELETON-CENSUS.log
echo PP12-F5-STRUCTURE-REPLAY-PASS
