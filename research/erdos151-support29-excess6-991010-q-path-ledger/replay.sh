#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SOURCE.sha256
node control.js roster.csv | diff -u REPLAY.log -
older=${1:-../erdos151-support29-excess6-991010-forced-spare-ledger/REPLAY.log}
node compare.js "$older" REPLAY.log | diff -u DELTA.log -
