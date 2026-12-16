#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp)
trap 'rm -f "$t"' EXIT
check(){ node "$1" > "$t"; cmp "$2" "$t"; }
check chord-match.js CHORD.log
check partial-control.js PARTIAL.log
check csp.js CSP.log
check csp-control.js CEILING.log
