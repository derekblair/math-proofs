#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
sha256sum -c SEALED.sha256
t=$(mktemp)
trap 'rm -f "$t"' EXIT HUP INT TERM
node control.js > "$t"
cmp "$t" REPLAY.log
cat "$t"
