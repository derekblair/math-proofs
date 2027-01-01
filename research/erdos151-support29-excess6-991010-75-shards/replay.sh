#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node shape-whitelist.js | sed -n 's/^SHAPES //p' | python3 -c 'import json,sys; a=json.load(open("SHAPES.json"));b=json.load(sys.stdin);assert {w:b[w] for w in a}==a'
python3 independent.py | diff -u INDEPENDENT.log -
python3 summary.py | diff -u SUMMARY.log -
if [ "${1:-}" != "audit-only" ]; then
 unset STATUS STATUS_SET CHART_DATA SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
 for i in 0 1 2 3; do
   env SKLOG=1 STATUS_SET="$(cat "STATUS-GATE$i.csv")" node packet-augmented.js | diff -u "PACKET-GATE$i.log" -
 done
fi
