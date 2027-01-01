#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
env SKLOG=1 node control-pure.js | diff -u PURE.log -
env SKLOG=1 node control-no-reciprocal.js | diff -u NO-RECIPROCAL.log -
node roster.js PURE.log NO-RECIPROCAL.log | diff -u ROSTER.log -
