#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL DMAX DMIN QUICK ONLY_KEY
node compare-source.js
env SKLOG=1 STATUS=000 DMIN=6 MODES=ONE node control-full.js | grep -E '^sketch 000 0 |^10-10-10-residual statuses 000 packet mode 0 ' | diff -u FULL-PACKET.log -
env SKLOG=1 STATUS=000 DMIN=6 ONLY_KEY='3:2|3:2|3:2;0;;;cyc4;s2' node control-filtered.js | diff -u FILTERED.log -
env DMIN=6 node roster.js < FILTERED.log | diff -u ROSTER.log -
node partition.js | diff -u PARTITION.log -
