#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
w=$(mktemp)
trap 'rm -f "$w"' EXIT HUP INT TERM
node control.js >"$w"
cmp "$w" REPLAY.log
cat "$w"
