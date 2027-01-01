#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET CHART_DATA SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
node literal-guards.js | diff -u LITERAL.log -
if [ "${1:-}" != "audit-only" ]; then
  env SKLOG=1 STATUS_SET="$(cat STATUS-DONE71.csv)" node packet-draft.js | diff -u PACKET-DONE71.log -
  env SKLOG=1 STATUS_SET="$(cat STATUS-PROJECT15.csv)" node packet-projection.js | diff -u PACKET-PROJECT15.log -
  env SKLOG=1 STATUS_SET=000000 node packet-independent-E.js | diff -u PACKET-INDEPENDENT-E.log -
  env SKLOG=1 STATUS_SET=000000 node packet-independent-tight.js | diff -u PACKET-INDEPENDENT-TIGHT.log -
fi
python3 summary.py | diff -u SUMMARY.log -
