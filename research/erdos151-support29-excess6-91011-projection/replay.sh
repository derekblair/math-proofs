#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
printf '%s\n' '55fd33c09de671903602c1f9add245e296025b724bda697a3f267187ee365463  roster.js' | sha256sum -c -
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES DIAG HIGHCHART FULL
env SKLOG=1 STATUS_SET=020,320,230 node control.js | diff -u REPLAY.log -
node roster.js < REPLAY.log | diff -u ROSTER.log -
node projection-control.js | diff -u PROJECTION.log -
