#!/usr/bin/env bash
set -euo pipefail
sha256sum -c SOURCE.sha256
unset ONE NOGEN NOREC MASK SKIP
R9=0 node control.js | diff -u REPLAY.log -
R9=0 node roster.js < REPLAY.log | diff -u ROSTER.log -
node skeletons.js | diff -u SKELETON.log -
R9=0 MASK=-1 node control.js | grep '^Fano flag' | diff -u FANO.log -
