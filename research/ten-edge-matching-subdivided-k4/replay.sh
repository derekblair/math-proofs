#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
a=$(mktemp)
c=$(mktemp)
trap 'rm -f "$a" "$c"' EXIT HUP INT TERM
node check.js > "$a"
cmp CHECK.log "$a"
node closure.js ../sparse-ten-edge-frontier/P11-INV.log > "$c"
cmp CLOSURE.log "$c"
printf '%s\n' 'exact signed and quotient replays passed'
