#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
x=$(mktemp)
trap 'rm -f "$x"' EXIT HUP INT TERM
node control.js > "$x"
cmp "$x" REPLAY.log
cat "$x"
