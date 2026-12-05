#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
check() { node "$1" > "$t/out"; cmp "$2" "$t/out"; }
check order31-mask.js ORDER31.log
check csp.js CSP.log
check csp-control.js CEILING.log
check incidence-m11.js INCIDENCE.log
check boundary-csp.js BOUNDARY.log
check boundary-control.js BOUNDARY-CEILING.log
