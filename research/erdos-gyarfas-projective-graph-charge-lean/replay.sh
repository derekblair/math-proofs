#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
"${LEAN:-lean}" -j1 GraphCharge.lean >"$tmp/LEAN.log"
cmp LEAN.log "$tmp/LEAN.log"
cat "$tmp/LEAN.log"
