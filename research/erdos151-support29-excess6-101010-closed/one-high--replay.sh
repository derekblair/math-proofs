#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL DMAX DMIN QUICK ONLY_KEY
node compare-source.js
env SKLOG=1 STATUS=003 MODES=ONE node control-full.js | grep -E '^sketch 003 0 |^10-10-10-residual statuses 003 packet mode 0 ' | diff -u FULL-PACKET.log -
env SKLOG=1 STATUS=003 ONLY_KEY='2:1|4:3;2;1;1,2;cyc;s3' node control-filtered.js | diff -u FILTERED.log -
node roster.js < FILTERED.log | diff -u ROSTER.log -
