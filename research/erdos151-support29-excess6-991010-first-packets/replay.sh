#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET CHART_DATA SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
env STATUS_SET="$(cat STATUS-309.csv)" node skeleton-draft.js | diff -u SKELETON-309.log -
python3 independent-skeleton.py | diff -u INDEPENDENT.log -
env SKLOG=1 STATUS_SET="$(cat STATUS-EASY80.csv)" node packet-draft.js | diff -u PACKET-EASY80.log -
python3 summary.py | diff -u SUMMARY.log -
