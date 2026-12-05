#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
"${LEAN:-lean}" -j1 Order14Coefficient.lean >"$d/LEAN.log"
cmp LEAN.log "$d/LEAN.log"
cat "$d/LEAN.log"
