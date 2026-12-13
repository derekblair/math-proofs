#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
w=$(mktemp -d);trap 'rm -rf "$w"' EXIT
python3 id30.py > "$w/design.log";diff -u design.log "$w/design.log"
python3 pilot30.py > "$w/pilot.log";diff -u pilot.log "$w/pilot.log"
tail -1 "$w/design.log";tail -1 "$w/pilot.log"
