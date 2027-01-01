#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL DMAX QUICK
env SKLOG=1 STATUS_SET=001,011,012,013,022,023 node control-six.js | diff -u SIX.log -
env SKLOG=1 node control-033.js | diff -u 033.log -
{ node roster-six.js < SIX.log; node roster-033.js < 033.log; } | diff -u ROSTER.log -
