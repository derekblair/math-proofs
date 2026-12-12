#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
node check.js >"$t/CHECK.log"; cmp CHECK.log "$t/CHECK.log"
"${LEAN:-lean}" SurfaceBudget.lean >"$t/LEAN.log"; cmp LEAN.log "$t/LEAN.log"
