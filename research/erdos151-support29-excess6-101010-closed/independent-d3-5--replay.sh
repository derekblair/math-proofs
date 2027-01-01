#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL DMAX DMIN QUICK
env SKLOG=1 STATUS=000 DMIN=3 DMAX=5 node control.js | diff -u REPLAY.log -
env DMIN=3 DMAX=5 node roster.js < REPLAY.log | diff -u ROSTER.log -
