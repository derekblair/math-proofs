#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
pilot="${TOMAR_PILOT_SOURCE:-$here/../tomar-trivial-stabilizer-pilot}"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -a "$here/." "$work/"
for file in README.md affine.js combine-receipts.py grid-order.js manifest.js master.js project.js run.js worker.js; do
 cp "$pilot/$file" "$work/$file"
done
cd "$work"
cp ARCHIVE.sha256 SHA256SUMS
sha256sum -c SHA256SUMS
case "${1:-}" in
 --receipts-only)
   python3 combine-receipts.py PRODUCTION-0-16384 0 16384 | cmp PRODUCTION-0-16384.log -
   python3 join-f3.py PRODUCTION-0-16384 F3-0-16384 RANGES-0-16384.txt | cmp F3-MATCH.log -
   ;;
 "") ./replay-production.sh ;;
 *) echo 'Usage: replay.sh [--receipts-only]' >&2; exit 2 ;;
esac
