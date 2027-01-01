#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset STATUS STATUS_SET SKLOG SKONLY NOCOMPLETE MODES FULL
env SKLOG=1 SKONLY=1 node control.js | diff -u CENSUS.log -
env SKLOG=1 STATUS_SET=000,100,200 node control.js | diff -u CLOSED.log -
{ env FULL=1 node roster.js < CENSUS.log; node roster.js < CLOSED.log; } | diff -u FIRST-ROSTER.log -
env SKLOG=1 STATUS_SET=002,022,032,003,303,013,023,323,033,233 node control.js | diff -u ADJ-REPLAY.log -
node roster.js < ADJ-REPLAY.log | diff -u ADJ-ROSTER.log -
env SKLOG=1 STATUS_SET=010,110,210,310,120,220,130 node control.js | diff -u SEVEN-REPLAY.log -
node roster.js < SEVEN-REPLAY.log | diff -u SEVEN-ROSTER.log -
node S3-control.js | diff -u S3-REPLAY.log -
